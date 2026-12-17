import ExoticS4.Paper.Manifold.SatelliteCollarAbsorptionEmbedding

/-! # Absorption in the actual satellite exterior collar

Use the proved radial annulus coordinates and planar absorption inside the
original meridian-longitude-normal collar at any positive normal scale
(X l.1445–1451). The complement
of the open longitude-normal rectangle is retained pointwise.
-/

open Set Topology Metric CategoryTheory Limits
open scoped unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

open private arg_exp_original from
  ExoticS4.Paper.Manifold.SatelliteCollarAbsorptionEmbedding

private theorem exp_mem_centeredArc (z : originalRectangle) :
    Circle.exp z.val.re ∈ Circle.centeredArc 2 ↔ |z.val.re| < 2 := by
  constructor
  · rintro ⟨t, ht, he⟩
    have ha : Complex.arg (Circle.exp t : ℂ) = t := by
      apply Circle.arg_exp
      · linarith [(abs_lt.mp (show |t| < 2 from ht)).1, Real.pi_gt_three]
      · linarith [(abs_lt.mp (show |t| < 2 from ht)).2, Real.pi_gt_three]
    have ht' : t = z.val.re := by
      simpa only [ha, arg_exp_original] using congrArg (fun w : Circle ↦ Complex.arg w.val) he
    exact ht' ▸ ht
  · exact fun h ↦ ⟨z.val.re, h, rfl⟩

variable (p : ℕ) (hp : Odd p) (δ : ℝ≥0ˣ)

/-- The open rectangle in the actual exterior collar, including the
boundary's zero normal slice (X l.1445–1451). -/
def exteriorRectangleInterior : Set (Exterior p hp) :=
  scaledKnotBoundaryCollar p hp δ '' ((univ ×ˢ Circle.centeredArc 2) ×ˢ Iio (2 : ℝ≥0))

/-- The rectangle interior is open in the original exterior, including
its torus-boundary points (X l.1445–1451). -/
theorem exteriorRectangleInterior_open : IsOpen (exteriorRectangleInterior p hp δ) :=
  (scaledKnotBoundaryCollar_isOpenEmbedding p hp δ).isOpenMap _
    ((isOpen_univ.prod (Circle.isOpen_centeredArc _)).prod isOpen_Iio)

private theorem exteriorSection_mem_interior (q : Circle × originalRectangle) :
    exteriorSection p hp δ q ∈ exteriorRectangleInterior p hp δ ↔
      |q.2.val.re| < 2 ∧ q.2.val.im < 1 := by
  change scaledKnotBoundaryCollar p hp δ _ ∈ scaledKnotBoundaryCollar p hp δ '' _ ↔ _
  rw [(scaledKnotBoundaryCollar_isOpenEmbedding p hp δ).injective.mem_set_image]
  simp only [ContinuousMap.coe_mk, mem_prod, mem_univ, true_and, exp_mem_centeredArc]
  exact and_congr Iff.rfl (show q.2.val.im + 1 < 2 ↔ q.2.val.im < 1 from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

private theorem interior_subset_exteriorSection :
    exteriorRectangleInterior p hp δ ⊆ range (exteriorSection p hp δ) := by
  rintro _ ⟨⟨⟨w, v⟩, n⟩, ⟨⟨_, ⟨t, ht, rfl⟩⟩, hn⟩, rfl⟩
  let z : originalRectangle := ⟨Complex.mk t (n.val - 1), (show |t| ≤ 2 ∧ |n.val - 1| ≤ 1 from
    ⟨(show |t| < 2 from ht).le, abs_le.mpr ⟨by linarith [n.property],
      by linarith [show n.val < 2 from hn]⟩⟩)⟩
  refine ⟨(w, z), ?_⟩
  exact congrArg (fun m : ℝ≥0 ↦ scaledKnotBoundaryCollar p hp δ ((w, Circle.exp t), m))
    (Subtype.ext (sub_add_cancel n.val 1))

/-- The closed exterior region outside the open longitude-normal
rectangle (X l.1445–1451). -/
def outsideRectangle : Set (Exterior p hp) := (exteriorRectangleInterior p hp δ)ᶜ

private def outsideInExterior : C(outsideRectangle p hp δ, Exterior p hp) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

private theorem outsideInExterior_closed : IsClosedEmbedding (outsideInExterior p hp δ) :=
  (exteriorRectangleInterior_open p hp δ).isClosed_compl.isClosedEmbedding_subtypeVal

private def outsideInComplement : C(outsideRectangle p hp δ, cutComplement p hp) :=
  (exteriorInComplement p hp).comp (outsideInExterior p hp δ)

private theorem outsideInComplement_closed : IsClosedEmbedding (outsideInComplement p hp δ) :=
  (exteriorInComplement_closed p hp).comp (outsideInExterior_closed p hp δ)

private theorem exteriorSection_outside_cover :
    range (exteriorSection p hp δ) ∪ range (outsideInExterior p hp δ) = univ := by
  exact eq_univ_of_forall fun x ↦ (Classical.em (x ∈ exteriorRectangleInterior p hp δ)).elim
    (fun h ↦ Or.inl (interior_subset_exteriorSection p hp δ h)) (fun h ↦ Or.inr ⟨⟨x, h⟩, rfl⟩)

private theorem sourceSection_outside_cover :
    range (sourceSection p hp δ) ∪ range (outsideInComplement p hp δ) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨r, rfl⟩ | ⟨e, rfl⟩ :=
    (Set.ext_iff.mp (retained_exterior_cover p hp) x).mpr (mem_univ x)
  · refine Or.inl ⟨collarSectionCoordinates (retainedCollarCoordinates r), ?_⟩
    simp only [sourceSection_collar, collarInComplement, ContinuousMap.comp_apply,
      Homeomorph.coe_toContinuousMap, Homeomorph.symm_apply_apply]
  · by_cases he : e ∈ exteriorRectangleInterior p hp δ
    · obtain ⟨q, hq⟩ := interior_subset_exteriorSection p hp δ he
      exact Or.inl ⟨originalSectionCoordinates q, (sourceSection_original p hp δ q).trans
        (congrArg (exteriorInComplement p hp) hq)⟩
    · exact Or.inr ⟨⟨e, he⟩, rfl⟩

private def sectionProductHomeomorph :
    Circle × (originalRectangle ∪ attachedRectangle : Set ℂ) ≃ₜ Circle × originalRectangle :=
  (Homeomorph.refl Circle).prodCongr sectionHomeomorph

/-- Absorb the full local source into the original exterior rectangle,
retaining the meridian parameter (X l.1445–1451). -/
def absorbedSection : C(Circle × (originalRectangle ∪ attachedRectangle : Set ℂ), Exterior p hp) :=
  (exteriorSection p hp δ).comp sectionProductHomeomorph.toContinuousMap

private theorem absorbedSection_closed : IsClosedEmbedding (absorbedSection p hp δ) :=
  (exteriorSection_closed p hp δ).comp sectionProductHomeomorph.isClosedEmbedding

private theorem absorbedSection_outside_cover :
    range (absorbedSection p hp δ) ∪ range (outsideInExterior p hp δ) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨r, hr⟩ | ⟨y, hy⟩ :=
    (Set.ext_iff.mp (exteriorSection_outside_cover p hp δ) x).mpr (mem_univ x)
  · exact Or.inl ⟨sectionProductHomeomorph.symm r, by
      simpa only [absorbedSection, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
        Homeomorph.apply_symm_apply] using hr⟩
  · exact Or.inr ⟨y, hy⟩

private theorem sectionProductHomeomorph_fixed (q : Circle × originalRectangle)
    (hq : exteriorSection p hp δ q ∉ exteriorRectangleInterior p hp δ) :
    sectionProductHomeomorph (originalSectionCoordinates q) = q := by
  have he : |q.2.val.re| = 2 ∨ q.2.val.im = 1 := by
    by_contra h
    push Not at h
    exact hq ((exteriorSection_mem_interior p hp δ q).mpr
      ⟨lt_of_le_of_ne q.2.property.1 h.1,
        lt_of_le_of_ne (abs_le.mp q.2.property.2).2 h.2⟩)
  exact Prod.ext rfl (Subtype.ext (absorb_fixed_edges q.2.property
    (he.elim Or.inl (fun hy ↦ Or.inr (Or.inl hy)))))

private theorem source_absorbed_overlap
    (q : Circle × (originalRectangle ∪ attachedRectangle : Set ℂ))
    (y : outsideRectangle p hp δ) :
    sourceSection p hp δ q = outsideInComplement p hp δ y ↔
      absorbedSection p hp δ q = outsideInExterior p hp δ y := by
  constructor
  · intro h
    obtain ⟨r, rfl, hr⟩ := (sourceSection_eq_exterior_iff p hp δ q y.val).mp h
    change exteriorSection p hp δ (sectionProductHomeomorph (originalSectionCoordinates r)) = y.val
    rw [sectionProductHomeomorph_fixed p hp δ r (by rw [hr]; exact y.property)]
    exact hr
  · intro h
    have hfix := sectionProductHomeomorph_fixed p hp δ (sectionProductHomeomorph q) (by
      change absorbedSection p hp δ q ∉ exteriorRectangleInterior p hp δ
      rw [h]
      exact y.property)
    have hq : originalSectionCoordinates (sectionProductHomeomorph q) = q :=
      sectionProductHomeomorph.injective hfix
    rw [← hq, sourceSection_original]
    exact congrArg (exteriorInComplement p hp) h

private def Overlap : Set ((Circle × (originalRectangle ∪ attachedRectangle : Set ℂ)) ×
    outsideRectangle p hp δ) :=
  {q | absorbedSection p hp δ q.1 = outsideInExterior p hp δ q.2}

private def overlapLeft : C(Overlap p hp δ,
    Circle × (originalRectangle ∪ attachedRectangle : Set ℂ)) :=
  ⟨fun q ↦ q.val.1, continuous_fst.comp continuous_subtypeVal⟩

private def overlapRight : C(Overlap p hp δ, outsideRectangle p hp δ) :=
  ⟨fun q ↦ q.val.2, continuous_snd.comp continuous_subtypeVal⟩

private theorem sourceSquare : IsPushout (TopCat.ofHom (overlapLeft p hp δ))
    (TopCat.ofHom (overlapRight p hp δ)) (TopCat.ofHom (sourceSection p hp δ))
    (TopCat.ofHom (outsideInComplement p hp δ)) :=
  IsPushout.of_isClosedEmbedding_of_range_union_range
    (TopCat.ext fun q ↦ (source_absorbed_overlap p hp δ q.val.1 q.val.2).mpr q.property)
    (sourceSection_closed p hp δ) (outsideInComplement_closed p hp δ)
    (sourceSection_outside_cover p hp δ) (fun x y h ↦
      ⟨⟨(x, y), (source_absorbed_overlap p hp δ x y).mp h⟩, rfl, rfl⟩)

private theorem targetSquare : IsPushout (TopCat.ofHom (overlapLeft p hp δ))
    (TopCat.ofHom (overlapRight p hp δ)) (TopCat.ofHom (absorbedSection p hp δ))
    (TopCat.ofHom (outsideInExterior p hp δ)) :=
  IsPushout.of_isClosedEmbedding_of_range_union_range
    (TopCat.ext fun q ↦ q.property) (absorbedSection_closed p hp δ)
    (outsideInExterior_closed p hp δ) (absorbedSection_outside_cover p hp δ)
    (fun x y h ↦ ⟨⟨(x, y), h⟩, rfl, rfl⟩)

/-- The actual compact cut complement is homeomorphic to the original
knot exterior by explicit collar reparametrization. It uses the original
meridian coordinate, the radial parametrization of the retained annulus,
and the displayed planar absorption; the exterior outside the chosen
rectangle is fixed pointwise (X l.1445–1451). -/
def cutComplementHomeomorph : cutComplement p hp ≃ₜ Exterior p hp :=
  TopCat.homeoOfIso ((sourceSquare p hp δ).isoPushout ≪≫ (targetSquare p hp δ).isoPushout.symm)

/-- On the complete local source the global homeomorphism is exactly
the explicit planar collar absorption (X l.1445–1451). -/
@[simp] theorem cutComplementHomeomorph_source
    (q : Circle × (originalRectangle ∪ attachedRectangle : Set ℂ)) :
    cutComplementHomeomorph p hp δ (sourceSection p hp δ q) = absorbedSection p hp δ q := by
  have h : TopCat.ofHom (sourceSection p hp δ) ≫ (sourceSquare p hp δ).isoPushout.hom ≫
      (targetSquare p hp δ).isoPushout.inv = TopCat.ofHom (absorbedSection p hp δ) := by
    rw [← Category.assoc, (sourceSquare p hp δ).inl_isoPushout_hom,
      (targetSquare p hp δ).inl_isoPushout_inv]
  exact ConcreteCategory.congr_hom h q

/-- Outside the open longitude-normal rectangle the original exterior
inclusion is retained pointwise (X l.1445–1451). -/
private theorem cutComplementHomeomorph_outside (q : outsideRectangle p hp δ) :
    cutComplementHomeomorph p hp δ (outsideInComplement p hp δ q) = q.val := by
  have h : TopCat.ofHom (outsideInComplement p hp δ) ≫ (sourceSquare p hp δ).isoPushout.hom ≫
      (targetSquare p hp δ).isoPushout.inv = TopCat.ofHom (outsideInExterior p hp δ) := by
    rw [← Category.assoc, (sourceSquare p hp δ).inr_isoPushout_hom,
      (targetSquare p hp δ).inr_isoPushout_inv]
  exact ConcreteCategory.congr_hom h q

/-- The reparametrization fixes each original exterior point outside the
open longitude-normal rectangle (X l.1445–1451). -/
theorem cutComplementHomeomorph_exterior_of_notMem (x : Exterior p hp)
    (hx : x ∉ exteriorRectangleInterior p hp δ) :
    cutComplementHomeomorph p hp δ (exteriorInComplement p hp x) = x :=
  cutComplementHomeomorph_outside p hp δ ⟨x, hx⟩

/-- The entire inner face of the added collar is carried to the original
boundary torus. The longitude is divided by two and the original meridian
is unchanged (X l.1445–1451). -/
theorem absorbedSection_innerFace (q : Circle × I) :
    absorbedSection p hp δ (collarSectionCoordinates (q, 0)) =
      knotBoundary p hp (q.1, Circle.exp ((q.2.val - 1 / 2) / 2)) := by
  have hx : |q.2.val - 1 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [q.2.property.1], by linarith [q.2.property.2]⟩
  change scaledKnotBoundaryCollar p hp δ ((q.1,
    Circle.exp (absorb (Complex.mk (q.2.val - 1 / 2) ((0 : I).val - 2))).re),
      ⟨(absorb (Complex.mk (q.2.val - 1 / 2) ((0 : I).val - 2))).im + 1, _⟩) = _
  simp only [Set.Icc.coe_zero, zero_sub, absorb_inner_edge hx]
  exact (congrArg (fun n : ℝ≥0 ↦ scaledKnotBoundaryCollar p hp δ
    ((q.1, Circle.exp ((q.2.val - 1 / 2) / 2)), n))
      (show (⟨(-1 : ℝ) + 1, _⟩ : ℝ≥0) = 0 from Subtype.ext (by norm_num))).trans
        (scaledKnotBoundaryCollar_zero p hp δ (q.1, Circle.exp ((q.2.val - 1 / 2) / 2)))

/-- The two actual feet after collar absorption, as parametrized
rectangles on the original boundary torus (X l.1445–1451). -/
def absorbedFootBoundary (i : Fin 2) : C(I × I, Circle × Circle) :=
  ⟨fun q ↦ (collarFootAngle i q, Circle.exp ((q.2.val - 1 / 2) / 2)),
    (collarFootAngle i).continuous.prodMk
      (Circle.exp.continuous.comp
        (((continuous_subtypeVal.comp continuous_snd).sub continuous_const).div_const _))⟩

/-- The explicit global reparametrization transports every point of both
actual feet, including their edges, to the displayed original-boundary
rectangles (X l.1445–1451). -/
@[simp] theorem cutComplementHomeomorph_foot (i : Fin 2) (q : I × I) :
    cutComplementHomeomorph p hp δ (feetInComplement p hp (i, q)) =
      knotBoundary p hp (absorbedFootBoundary i q) := by
  rw [← collarInComplement_foot p hp i q,
    ← sourceSection_collar p hp δ ((collarFootAngle i q, q.2), 0),
    cutComplementHomeomorph_source, absorbedSection_innerFace]
  rfl

include p hp in
/-- Each transported foot is a closed embedded rectangle in the original
boundary torus; this follows from the actual foot embedding and the
proved complement homeomorphism (X l.1445–1451). -/
theorem absorbedFootBoundary_closed (i : Fin 2) :
    IsClosedEmbedding (absorbedFootBoundary i) := by
  apply (absorbedFootBoundary i).continuous.isClosedEmbedding
  intro q r h
  have he := (cutComplementHomeomorph_foot p hp (1 : ℝ≥0ˣ) i q).trans
    ((congrArg (knotBoundary p hp) h).trans (cutComplementHomeomorph_foot p hp (1 : ℝ≥0ˣ) i r).symm)
  exact congrArg Prod.snd ((feetInComplement_closed p hp).injective
    ((cutComplementHomeomorph p hp (1 : ℝ≥0ˣ)).injective he))

include p hp in
/-- The two transported rectangles are disjoint on the original boundary
torus, including all boundary edges (X l.1445–1451). -/
theorem absorbedFootBoundary_disjoint : Pairwise fun i j ↦
    Disjoint (range (absorbedFootBoundary i)) (range (absorbedFootBoundary j)) := by
  intro i j hij
  apply disjoint_range_iff.mpr
  intro q r h
  have he := (cutComplementHomeomorph_foot p hp (1 : ℝ≥0ˣ) i q).trans
    ((congrArg (knotBoundary p hp) h).trans (cutComplementHomeomorph_foot p hp (1 : ℝ≥0ˣ) j r).symm)
  exact hij (congrArg Prod.fst ((feetInComplement_closed p hp).injective
    ((cutComplementHomeomorph p hp (1 : ℝ≥0ˣ)).injective he)))

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
