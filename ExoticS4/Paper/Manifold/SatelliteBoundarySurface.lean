import ExoticS4.Paper.Manifold.MarkedAnnulusAttachment
import TauCeti.Topology.Circle.Arc

/-!
# The boundary faces of the compact satellite bar

In the annulus attachment of X (2.6), l.857–873, the meridian runs along
the outer cuff of the pants. The other longitude arc supplies a replacement
for the outer wall of the pants product. Its endpoint circles have the same
height and meridian parameters as the original wall.
-/

open Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

/-- The two horizontal pants and the walls on their two inner cuffs. -/
def retainedFaces : Set (Pants × I) :=
  {q | q.2 = 0 ∨ q.2 = 1 ∨ ‖(q.1 : ℂ)‖ = 1 / 4 ∨ ‖(q.1 : ℂ) - 1‖ = 1 / 4}

private theorem retainedFaces_closed : IsClosed retainedFaces :=
  (isClosed_eq continuous_snd continuous_const).union <|
    (isClosed_eq continuous_snd continuous_const).union <|
      (isClosed_eq (continuous_norm.comp (continuous_subtypeVal.comp continuous_fst))
        continuous_const).union (isClosed_eq (by fun_prop) continuous_const)

private instance : CompactSpace retainedFaces := isCompact_iff_compactSpace.mp retainedFaces_closed.isCompact

/-- The boundary of the pants product as the union of its ends and three side walls. -/
def pantsProductBoundary := retainedFaces ∪ range pantsAnnulus

/-- The parametrized outer wall consists exactly of the points of radius two. -/
theorem mem_outerWall (q : Pants × I) :
    q ∈ range pantsAnnulus ↔ ‖(q.1 : ℂ)‖ = 2 := by
  constructor
  · rintro ⟨a, rfl⟩
    change ‖2 * (a.1 : ℂ)‖ = 2
    simp
  · intro h
    let z : Circle := ⟨(q.1 : ℂ) / 2, by
      apply mem_sphere_zero_iff_norm.mpr
      simp [h]⟩
    refine ⟨(z, q.2), Prod.ext (Subtype.ext ?_) rfl⟩
    change 2 * ((q.1 : ℂ) / 2) = _
    ring

private theorem interior_compactPants :
    interior StandardMarking.compactPants =
      {z : ℂ | 1 / 4 < ‖z‖ ∧ 1 / 4 < ‖z - 1‖ ∧ ‖z‖ < 2} := by
  have e : StandardMarking.compactPants = (Metric.ball 0 (1 / 4))ᶜ ∩
      ((Metric.ball 1 (1 / 4))ᶜ ∩ Metric.closedBall 0 2) := by
    ext z
    simp [StandardMarking.compactPants, Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm]
  rw [e, interior_inter, interior_inter, interior_compl, interior_compl,
    closure_ball _ (by norm_num), closure_ball _ (by norm_num), interior_closedBall _ (by norm_num)]
  ext z
  simp [Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm]

/-- In the ambient solid cylinder coordinates the five faces give exactly the topological
frontier of the closed pants product. -/
theorem mem_pantsProductBoundary_iff_frontier (q : Pants × I) :
    q ∈ pantsProductBoundary ↔ ((q.1 : ℂ), (q.2 : ℝ)) ∈
      frontier (StandardMarking.compactPants ×ˢ Icc (0 : ℝ) 1) := by
  have hc := StandardMarking.isCompact_compactPants.isClosed.prod
    (isClosed_Icc : IsClosed (Icc (0 : ℝ) 1))
  rw [frontier, hc.closure_eq, interior_prod_eq, interior_compactPants, interior_Icc]
  change (q ∈ retainedFaces ∨ q ∈ range pantsAnnulus) ↔ _
  rw [mem_outerWall]
  have hz := q.1.property
  change 1 / 4 ≤ ‖(q.1 : ℂ)‖ ∧ 1 / 4 ≤ ‖(q.1 : ℂ) - 1‖ ∧ ‖(q.1 : ℂ)‖ ≤ 2 at hz
  have h₀ : q.2 = 0 ↔ (q.2 : ℝ) = 0 := Subtype.ext_iff
  have h₁ : q.2 = 1 ↔ (q.2 : ℝ) = 1 := Subtype.ext_iff
  change ((_ ∨ _ ∨ _ ∨ _) ∨ _) ↔ (_ ∧ _) ∧ ¬((_ ∧ _ ∧ _) ∧ _ ∧ _)
  rw [h₀, h₁]
  have hq : (q.1 : ℂ) ∈ StandardMarking.compactPants ∧ (q.2 : ℝ) ∈ Icc 0 1 :=
    ⟨q.1.property, q.2.property⟩
  rw [and_iff_right hq]
  push Not
  grind [q.2.property.1, q.2.property.2]

private theorem retained_outer (a : Circle × I) :
    pantsAnnulus a ∈ retainedFaces ↔ a.2 = 0 ∨ a.2 = 1 := by
  have hr : ‖(outerCuff a.1 : ℂ)‖ = 2 := by change ‖2 * (a.1 : ℂ)‖ = 2; simp
  have hs := norm_sub_norm_le (outerCuff a.1 : ℂ) 1
  rw [hr, norm_one] at hs
  change (_ ∨ _ ∨ ‖(outerCuff a.1 : ℂ)‖ = _ ∨ _) ↔ _
  rw [hr]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · norm_num at h
    · change ‖(outerCuff a.1 : ℂ) - 1‖ = 1 / 4 at h
      linarith
  · exact Or.imp_right Or.inl

private def outsideAngle (t : I) : ℝ := -(1 / 2) - (2 * Real.pi - 1) * t.val

private theorem outsideAngle_mem (t : I) :
    outsideAngle t ∈ Icc (1 / 2 - 2 * Real.pi) (-(1 / 2)) := by
  have h : 0 ≤ 2 * Real.pi - 1 := by linarith [Real.pi_gt_three]
  constructor <;> dsimp [outsideAngle] <;>
    linarith [mul_nonneg h t.property.1, mul_le_mul_of_nonneg_left t.property.2 h]

private theorem outsideLongitude_range :
    range (fun t ↦ Circle.exp (outsideAngle t)) =
      (Circle.exp '' Ioo (-(1 / 2 : ℝ)) (1 / 2))ᶜ := by
  have hr : range outsideAngle = Icc (1 / 2 - 2 * Real.pi) (-(1 / 2)) := by
    refine (range_subset_iff.mpr outsideAngle_mem).antisymm fun x hx ↦ ?_
    have hp : 0 < 2 * Real.pi - 1 := by linarith [Real.pi_gt_three]
    let t : I := ⟨(-(1 / 2) - x) / (2 * Real.pi - 1), div_nonneg (by linarith [hx.2]) hp.le,
      (div_le_one hp).mpr (by linarith [hx.1])⟩
    refine ⟨t, ?_⟩
    change -(1 / 2) - (2 * Real.pi - 1) * ((-(1 / 2) - x) / (2 * Real.pi - 1)) = x
    field_simp
    ring
  change range (Circle.exp ∘ outsideAngle) = _
  rw [range_comp, hr, ← compl_inj_iff, TauCeti.compl_circleExp_image_Icc, compl_compl,
    sub_add_cancel]

private theorem outside_end {t : I} (ht : t = 0 ∨ t = 1) :
    Circle.exp (outsideAngle t) = longitudeArc t := by
  rcases ht with rfl | rfl
  · change Circle.exp _ = Circle.exp _; congr 1; simp [outsideAngle]
  · change Circle.exp _ = Circle.exp _
    rw [← Circle.exp_add_two_pi (outsideAngle 1)]
    congr 1
    dsimp [outsideAngle]
    ring

private theorem outside_injective : Function.Injective (fun t ↦ Circle.exp (outsideAngle t)) := by
  intro s t h
  have he := Circle.exp_injOn_Icc (by linarith : -(1 / 2 : ℝ) - (1 / 2 - 2 * Real.pi) <
    2 * Real.pi) (outsideAngle_mem s) (outsideAngle_mem t) h
  have hp : 2 * Real.pi - 1 ≠ 0 := by linarith [Real.pi_gt_three]
  exact Subtype.ext (mul_left_cancel₀ hp (sub_right_inj.mp he))

private theorem outside_meets_longitude {s t : I}
    (h : longitudeArc s = Circle.exp (outsideAngle t)) : t = 0 ∨ t = 1 := by
  by_contra! hne
  have ht₀ : (0 : ℝ) < t.val := lt_of_le_of_ne t.property.1 (Ne.symm (Subtype.coe_ne_coe.mpr hne.1))
  have ht₁ : t.val < 1 := lt_of_le_of_ne t.property.2 (Subtype.coe_ne_coe.mpr hne.2)
  have hp : 0 < 2 * Real.pi - 1 := by linarith [Real.pi_gt_three]
  have he := Circle.exp_injOn_Ioc (a := 1 / 2 - 2 * Real.pi) (b := 1 / 2) (by linarith)
    (x₁ := s.val - 1 / 2) ⟨by linarith [s.property.1, Real.pi_gt_three], by linarith [s.property.2]⟩
    (x₂ := outsideAngle t) ⟨by dsimp [outsideAngle]; linarith [mul_lt_mul_of_pos_left ht₁ hp],
      by linarith [(outsideAngle_mem t).2]⟩ h
  dsimp [outsideAngle] at he
  linarith [mul_pos hp ht₀, s.property.1]

variable (p : ℕ) (hp : Odd p)

/-- The complementary annulus on the actual remaining satellite torus, directed
from the bottom pants to the top pants. -/
def outsideAnnulus : C(Circle × I, Bar p hp) :=
  (fromExterior p hp).hom.comp <| (knotBoundary p hp).comp
    ⟨fun q ↦ (q.1, Circle.exp (outsideAngle q.2)), by unfold outsideAngle; fun_prop⟩

/-- In the satellite torus these are all points outside the open attaching strip. -/
theorem outsideAnnulus_range : range (outsideAnnulus p hp) =
    (fun q ↦ fromExterior p hp (knotBoundary p hp q)) ''
      {q : Circle × Circle | q.2 ∉ Circle.exp '' Ioo (-(1 / 2 : ℝ)) (1 / 2)} := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨(a.1, Circle.exp (outsideAngle a.2)), ?_, rfl⟩
    change Circle.exp (outsideAngle a.2) ∈ (Circle.exp '' Ioo _ _)ᶜ
    rw [← outsideLongitude_range]
    exact mem_range_self a.2
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    obtain ⟨t, rfl⟩ : w ∈ range (fun t ↦ Circle.exp (outsideAngle t)) := outsideLongitude_range ▸ hw
    exact ⟨(z, t), rfl⟩

theorem outsideAnnulus_closed : IsClosedEmbedding (outsideAnnulus p hp) := by
  refine (outsideAnnulus p hp).continuous.isClosedEmbedding fun x y h ↦ ?_
  have e := (knotBoundary_closed p hp).injective ((fromExterior_closed p hp).injective h)
  change (x.1, Circle.exp (outsideAngle x.2)) = (y.1, Circle.exp (outsideAngle y.2)) at e
  exact Prod.ext (Prod.mk.inj e).1 (outside_injective (Prod.mk.inj e).2)

/-- The two complete endpoint circles are glued without any meridian reparametrization. -/
theorem outsideAnnulus_end (a : Circle × I) (ht : a.2 = 0 ∨ a.2 = 1) :
    fromPants p hp (pantsAnnulus a) = outsideAnnulus p hp a := by
  change _ = fromExterior p hp (knotBoundary p hp (a.1, Circle.exp (outsideAngle a.2)))
  rw [outside_end ht]
  exact (bar_identify_iff p hp _ _).mpr ⟨a, rfl, rfl⟩

/-- The whole pants constituent meets the complementary annulus precisely at those circles. -/
theorem pants_eq_outsideAnnulus_iff (q : Pants × I) (a : Circle × I) :
    fromPants p hp q = outsideAnnulus p hp a ↔ q = pantsAnnulus a ∧ (a.2 = 0 ∨ a.2 = 1) := by
  constructor
  · intro h
    obtain ⟨b, _, he⟩ := (bar_identify_iff p hp _ _).mp h
    have ht := outside_meets_longitude (congrArg Prod.snd ((knotBoundary_closed p hp).injective he))
    exact ⟨(fromPants_closed p hp).injective (h.trans (outsideAnnulus_end p hp a ht).symm), ht⟩
  · rintro ⟨rfl, ht⟩
    exact outsideAnnulus_end p hp a ht

private abbrev Faces := retainedFaces ⊕ (Circle × I)

private theorem pantsAnnulus_injective : Function.Injective pantsAnnulus := by
  intro a b h
  have e : 2 * (a.1 : ℂ) = 2 * (b.1 : ℂ) := congrArg (fun q : Pants × I ↦ (q.1 : ℂ)) h
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) e))
    (congrArg (fun q : Pants × I ↦ q.2) h)

private def present : C(Faces, pantsProductBoundary) :=
  ⟨Sum.elim (fun q ↦ ⟨q.val, Or.inl q.property⟩) (fun a ↦ ⟨pantsAnnulus a, Or.inr ⟨a, rfl⟩⟩),
    (continuous_subtypeVal.subtype_mk _).sumElim (pantsAnnulus.continuous.subtype_mk _)⟩

private theorem present_quotient : IsQuotientMap present := by
  apply present.continuous.isClosedMap.isQuotientMap present.continuous
  rintro ⟨x, hx | ⟨a, rfl⟩⟩
  · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
  · exact ⟨Sum.inr a, rfl⟩

/-- Rotate the outer wall by `n` meridional turns while moving from the high pants to the low
pants. This direction agrees with the satellite spanning arc in X l.869–873. -/
def outerWallTurn (n : ℤ) : C(Circle × I, Circle × I) :=
  ⟨fun a ↦ (Circle.exp (n * (2 * Real.pi) * (1 - a.2.val)) * a.1, a.2), by fun_prop⟩

private theorem outerWallTurn_end (n : ℤ) (a : Circle × I) (h : a.2 = 0 ∨ a.2 = 1) :
    outerWallTurn n a = a := by
  obtain ⟨z, t⟩ := a
  rcases h with h | h <;> change t = _ at h <;> subst t <;>
    simp [outerWallTurn]

private def turnPieces (n : ℤ) : C(Faces, pantsProductBoundary) :=
  ⟨Sum.elim (fun q ↦ present (Sum.inl q)) (fun a ↦ present (Sum.inr (outerWallTurn n a))),
    (present.continuous.comp continuous_inl).sumElim
      (present.continuous.comp (continuous_inr.comp (outerWallTurn n).continuous))⟩

private theorem turnPieces_factors (n : ℤ) : Function.FactorsThrough (turnPieces n) present := by
  have cross (q : retainedFaces) (a : Circle × I) (e : present (Sum.inl q) = present (Sum.inr a)) :
      turnPieces n (Sum.inl q) = turnPieces n (Sum.inr a) := by
    change present (Sum.inl q) = present (Sum.inr (outerWallTurn n a))
    have hv : q.val = pantsAnnulus a := congrArg Subtype.val e
    rw [outerWallTurn_end n a ((retained_outer a).mp (hv ▸ q.property))]
    exact e
  intro x y he
  cases x with
  | inl x =>
    cases y with
    | inl y => exact he
    | inr y => exact cross x y he
  | inr x =>
    cases y with
    | inl y => exact (cross y x he.symm).symm
    | inr y =>
      rw [pantsAnnulus_injective (show pantsAnnulus x = pantsAnnulus y from congrArg Subtype.val he)]

private def turnBoundary (n : ℤ) := present_quotient.lift (turnPieces n) (turnPieces_factors n)

private theorem turnBoundary_present (n : ℤ) (a : Faces) :
    turnBoundary n (present a) = turnPieces n a :=
  ContinuousMap.congr_fun (present_quotient.lift_comp (turnPieces n) (turnPieces_factors n)) a

private theorem turnBoundary_cancel (m n : ℤ) (hmn : m = -n) (q : pantsProductBoundary) :
    turnBoundary m (turnBoundary n q) = q := by
  subst m
  obtain ⟨a | a, rfl⟩ := present_quotient.surjective q
  · rw [turnBoundary_present]
    exact turnBoundary_present _ (Sum.inl a)
  · rw [turnBoundary_present]
    change turnBoundary (-n) (present (Sum.inr (outerWallTurn n a))) = _
    rw [turnBoundary_present]
    change present (Sum.inr (outerWallTurn (-n) (outerWallTurn n a))) = _
    congr 2
    rcases a with ⟨z, t⟩
    simp [outerWallTurn, mul_assoc]

/-- The boundary Dehn twist along the complementary annulus, fixing both end pants pointwise. -/
def boundaryTwist (n : ℤ) : pantsProductBoundary ≃ₜ pantsProductBoundary where
  toFun := turnBoundary n
  invFun := turnBoundary (-n)
  left_inv := turnBoundary_cancel _ _ rfl
  right_inv := turnBoundary_cancel _ _ (neg_neg n).symm
  continuous_toFun := (turnBoundary n).continuous
  continuous_invFun := (turnBoundary (-n)).continuous

/-- The twist preserves the end pants and both inner walls pointwise. -/
theorem boundaryTwist_retained (n : ℤ) (q : retainedFaces) :
    boundaryTwist n ⟨q.val, Or.inl q.property⟩ = ⟨q.val, Or.inl q.property⟩ :=
  turnBoundary_present n (Sum.inl q)

/-- On the outer wall the same twist realizes the chosen meridional winding. -/
theorem boundaryTwist_outer (n : ℤ) (a : Circle × I) :
    boundaryTwist n ⟨pantsAnnulus a, Or.inr ⟨a, rfl⟩⟩ =
      ⟨pantsAnnulus (outerWallTurn n a), Or.inr ⟨_, rfl⟩⟩ :=
  turnBoundary_present n (Sum.inr a)

private def placeFaces : C(Faces, Bar p hp) :=
  ⟨Sum.elim (fun q ↦ fromPants p hp q.val) (outsideAnnulus p hp),
    ((fromPants p hp).hom.continuous.comp continuous_subtypeVal).sumElim
      (outsideAnnulus p hp).continuous⟩

private theorem sharedFace (q : retainedFaces) (a : Circle × I) :
    fromPants p hp q.val = outsideAnnulus p hp a ↔ q.val = pantsAnnulus a := by
  rw [pants_eq_outsideAnnulus_iff]
  exact and_iff_left_of_imp fun h ↦ (retained_outer a).mp (h ▸ q.property)

private theorem placeFaces_eq_iff (x y : Faces) :
    placeFaces p hp x = placeFaces p hp y ↔ present x = present y := by
  rw [Subtype.ext_iff]
  cases x with
  | inl x =>
    cases y with
    | inl y => exact (fromPants_closed p hp).injective.eq_iff
    | inr y => exact sharedFace p hp x y
  | inr x =>
    cases y with
    | inl y =>
      exact eq_comm.trans ((sharedFace p hp y x).trans eq_comm)
    | inr y =>
      exact (outsideAnnulus_closed p hp).injective.eq_iff.trans pantsAnnulus_injective.eq_iff.symm

/-- Replace the outer wall of the pants product with the complementary satellite annulus. -/
def boundarySurface : C(pantsProductBoundary, Bar p hp) :=
  present_quotient.lift (placeFaces p hp) (fun {x y} h ↦ (placeFaces_eq_iff p hp x y).mpr h)

private theorem boundarySurface_present (a : Faces) :
    boundarySurface p hp (present a) = placeFaces p hp a :=
  ContinuousMap.congr_fun (present_quotient.lift_comp (placeFaces p hp)
    (fun {x y} h ↦ (placeFaces_eq_iff p hp x y).mpr h)) a

/-- On the two pants ends and their inner walls the comparison is their actual inclusion. -/
theorem boundarySurface_retained (q : retainedFaces) :
    boundarySurface p hp ⟨q.val, Or.inl q.property⟩ = fromPants p hp q.val :=
  boundarySurface_present p hp (Sum.inl q)

/-- On the outer wall the comparison has the complementary longitude parametrization. -/
theorem boundarySurface_outer (a : Circle × I) :
    boundarySurface p hp ⟨pantsAnnulus a, Or.inr ⟨a, rfl⟩⟩ = outsideAnnulus p hp a :=
  boundarySurface_present p hp (Sum.inr a)

/-- The boundary faces embed together as one closed surface in the compact satellite bar. -/
theorem boundarySurface_closed : IsClosedEmbedding (boundarySurface p hp) := by
  let _ : CompactSpace pantsProductBoundary :=
    isCompact_iff_compactSpace.mp (retainedFaces_closed.isCompact.union (isCompact_range pantsAnnulus.continuous))
  refine (boundarySurface p hp).continuous.isClosedEmbedding fun x y h ↦ ?_
  obtain ⟨x, rfl⟩ := present_quotient.surjective x
  obtain ⟨y, rfl⟩ := present_quotient.surjective y
  rw [boundarySurface_present, boundarySurface_present] at h
  exact (placeFaces_eq_iff p hp x y).mp h

/-- The complete image, separately identifying the retained faces and the surviving torus annulus. -/
theorem boundarySurface_range : range (boundarySurface p hp) =
    fromPants p hp '' retainedFaces ∪ range (outsideAnnulus p hp) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨a | a, rfl⟩ := present_quotient.surjective q
    · exact Or.inl ⟨a.val, a.property, (boundarySurface_present p hp (Sum.inl a)).symm⟩
    · exact Or.inr ⟨a, (boundarySurface_present p hp (Sum.inr a)).symm⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨_, boundarySurface_retained p hp ⟨q, hq⟩⟩
    · exact ⟨_, boundarySurface_outer p hp a⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite
