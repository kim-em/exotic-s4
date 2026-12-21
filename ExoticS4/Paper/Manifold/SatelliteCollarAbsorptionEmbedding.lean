import ExoticS4.Paper.Manifold.SatelliteCollarReparametrization
import ExoticS4.Paper.Manifold.SatelliteCollarAbsorptionPlane
import ExoticS4.Paper.Manifold.SatelliteBoundaryCollarScale

/-! # The longitude-normal rectangle in the original satellite exterior

The explicit planar absorption uses the original meridian parameter and
a longitude interval strictly inside the principal-argument interval.
The normal coordinate is a positive rescaling of the exterior collar, including
its zero slice (X l.1445–1451).
-/

open Set Topology Metric CategoryTheory Limits
open scoped unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

private theorem isCompact_originalRectangle : IsCompact originalRectangle := by
  exact (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const))
    (fun z hz ↦ mem_closedBall_zero_iff.mpr
      ((Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hz.1, hz.2])))

instance : CompactSpace originalRectangle :=
  isCompact_iff_compactSpace.mp isCompact_originalRectangle

private theorem isCompact_attachedRectangle : IsCompact attachedRectangle := by
  exact (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)))
    (fun z hz ↦ mem_closedBall_zero_iff.mpr
      ((Complex.norm_le_abs_re_add_abs_im z).trans (by
        linarith [hz.1, abs_le.mpr (show -(2 : ℝ) ≤ z.im ∧ z.im ≤ 2 from
          ⟨hz.2.1, by linarith [hz.2.2]⟩)])))

instance : CompactSpace (originalRectangle ∪ attachedRectangle : Set ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_originalRectangle.union isCompact_attachedRectangle)

private theorem originalNormal_nonneg (z : originalRectangle) : 0 ≤ z.val.im + 1 := by
  linarith [(abs_le.mp z.property.2).1]

private theorem arg_exp_original (z : originalRectangle) :
    Complex.arg (Circle.exp z.val.re : ℂ) = z.val.re := by
  apply Circle.arg_exp
  · linarith [(abs_le.mp z.property.1).1, Real.pi_gt_three]
  · linarith [(abs_le.mp z.property.1).2, Real.pi_gt_three]

private theorem source_real_bound (z : (originalRectangle ∪ attachedRectangle : Set ℂ)) :
    |z.val.re| ≤ 2 := z.property.elim (fun h ↦ h.1) (fun h ↦ by linarith [h.1])

private theorem arg_exp_source (z : (originalRectangle ∪ attachedRectangle : Set ℂ)) :
    Complex.arg (Circle.exp z.val.re : ℂ) = z.val.re := by
  apply Circle.arg_exp
  · linarith [(abs_le.mp (source_real_bound z)).1, Real.pi_gt_three]
  · linarith [(abs_le.mp (source_real_bound z)).2, Real.pi_gt_three]

variable (p : ℕ) (hp : Odd p) (δ : ℝ≥0ˣ)

/-- The actual meridian-longitude-normal rectangle in the exterior.
At imaginary coordinate `-1` the inward normal coordinate is zero
(X l.1445–1451). -/
def exteriorSection : C(Circle × originalRectangle, Exterior p hp) :=
  (scaledKnotBoundaryCollar p hp δ).comp
    ⟨fun q ↦ ((q.1, Circle.exp q.2.val.re),
        ⟨q.2.val.im + 1, originalNormal_nonneg q.2⟩),
      (continuous_fst.prodMk (Circle.exp.continuous.comp
        (Complex.continuous_re.comp (continuous_subtypeVal.comp continuous_snd)))).prodMk
          ((Complex.continuous_im.comp (continuous_subtypeVal.comp continuous_snd)).add
            continuous_const |>.subtype_mk _)⟩

/-- The complete closed rectangle, including both meridional side faces,
embeds in the original exterior (X l.1445–1451). -/
theorem exteriorSection_closed : IsClosedEmbedding (exteriorSection p hp δ) := by
  apply (exteriorSection p hp δ).continuous.isClosedEmbedding
  intro q r h
  have he := (scaledKnotBoundaryCollar_isOpenEmbedding p hp δ).injective h
  exact Prod.ext (congrArg (fun t : (Circle × Circle) × ℝ≥0 ↦ t.1.1) he)
    (Subtype.ext (Complex.ext (by
      simpa only [arg_exp_original] using (show
        Complex.arg (Circle.exp q.2.val.re : ℂ) = Complex.arg (Circle.exp r.2.val.re : ℂ) from
          congrArg (fun t : (Circle × Circle) × ℝ≥0 ↦ Complex.arg t.1.2.val) he))
      (add_right_cancel (show q.2.val.im + 1 = r.2.val.im + 1 from
        congrArg (fun t : (Circle × Circle) × ℝ≥0 ↦ t.2.val) he))))

private def sourceExterior : C(Circle × (originalRectangle ∪ attachedRectangle : Set ℂ),
    cutComplement p hp) :=
  (exteriorInComplement p hp).comp ((scaledKnotBoundaryCollar p hp δ).comp
    ⟨fun q ↦ ((q.1, Circle.exp q.2.val.re), (q.2.val.im + 1).toNNReal),
      (continuous_fst.prodMk (Circle.exp.continuous.comp
        (Complex.continuous_re.comp (continuous_subtypeVal.comp continuous_snd)))).prodMk
          (by fun_prop)⟩)

private def sourceCollar : C(Circle × (originalRectangle ∪ attachedRectangle : Set ℂ),
    cutComplement p hp) :=
  (collarInComplement p hp).comp
    ⟨fun q ↦ ((q.1, projIcc 0 1 zero_le_one (q.2.val.re + 1 / 2)),
        projIcc 0 1 zero_le_one (q.2.val.im + 2)), by
      fun_prop⟩

private theorem sourceMaps_agree (q : Circle × (originalRectangle ∪ attachedRectangle : Set ℂ))
    (hy : q.2.val.im = -1) (hx : |q.2.val.re| ≤ 1 / 2) :
    sourceExterior p hp δ q = sourceCollar p hp q := by
  have ht : q.2.val.re + 1 / 2 ∈ I :=
    ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  dsimp only [sourceCollar, sourceExterior, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [hy, show -(1 : ℝ) + 1 = 0 by norm_num, Real.toNNReal_zero,
    show -(1 : ℝ) + 2 = 1 by norm_num, projIcc_of_mem _ ht,
    projIcc_of_mem _ (show (1 : ℝ) ∈ I by norm_num)]
  rw [show (⟨(1 : ℝ), _⟩ : I) = 1 from rfl,
    ← show collarOuterFace (q.1, ⟨q.2.val.re + 1 / 2, ht⟩) =
      ((q.1, ⟨q.2.val.re + 1 / 2, ht⟩), (1 : I)) from rfl,
    collarInComplement_outer, scaledKnotBoundaryCollar_zero]
  simp only [meridionalAnnulus, longitudeArc, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, add_sub_cancel_right]

private def sourceMap (q : Circle × (originalRectangle ∪ attachedRectangle : Set ℂ)) :
    cutComplement p hp :=
  if -1 ≤ q.2.val.im then sourceExterior p hp δ q else sourceCollar p hp q

private theorem sourceMap_on_attached
    (q : Circle × (originalRectangle ∪ attachedRectangle : Set ℂ))
    (hz : q.2.val ∈ attachedRectangle) : sourceMap p hp δ q = sourceCollar p hp q := by
  by_cases hy : -1 ≤ q.2.val.im
  · exact (ite_eq_left hy).trans (sourceMaps_agree p hp δ q (by linarith [hz.2.2]) hz.1)
  · exact ite_eq_right hy

private theorem sourceMap_continuous : Continuous (sourceMap p hp δ) := by
  let A := {q : Circle × (originalRectangle ∪ attachedRectangle : Set ℂ) | -1 ≤ q.2.val.im}
  let B := {q : Circle × (originalRectangle ∪ attachedRectangle : Set ℂ) |
    q.2.val ∈ attachedRectangle}
  have hA : IsClosed A := isClosed_le continuous_const
    (Complex.continuous_im.comp (continuous_subtypeVal.comp continuous_snd))
  have hB : IsClosed B := ((isClosed_le Complex.continuous_re.abs continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))).preimage
        (continuous_subtypeVal.comp continuous_snd)
  have hc : A ∪ B = univ := eq_univ_of_forall fun q ↦ q.2.property.elim
    (fun hz ↦ Or.inl (show -1 ≤ q.2.val.im from (abs_le.mp hz.2).1)) Or.inr
  apply continuousOn_univ.mp
  rw [← hc]
  apply ContinuousOn.union_of_isClosed _ _ hA hB
  · exact (sourceExterior p hp δ).continuous.continuousOn.congr fun q hq ↦ ite_eq_left hq
  · exact (sourceCollar p hp).continuous.continuousOn.congr fun q hq ↦
      sourceMap_on_attached p hp δ q hq

/-- The local source of the absorption, embedded by the original exterior
collar on the upper rectangle and by the actual retained product on the
added rectangle (X l.1445–1451). -/
def sourceSection : C(Circle × (originalRectangle ∪ attachedRectangle : Set ℂ),
    cutComplement p hp) := ⟨sourceMap p hp δ, sourceMap_continuous p hp δ⟩

private theorem sourceExterior_upper_injective
    (q r : Circle × (originalRectangle ∪ attachedRectangle : Set ℂ))
    (hq : -1 ≤ q.2.val.im) (hr : -1 ≤ r.2.val.im)
    (h : sourceExterior p hp δ q = sourceExterior p hp δ r) : q = r := by
  have he := (scaledKnotBoundaryCollar_isOpenEmbedding p hp δ).injective
    ((exteriorInComplement_closed p hp).injective h)
  exact Prod.ext (congrArg (fun t : (Circle × Circle) × ℝ≥0 ↦ t.1.1) he)
    (Subtype.ext (Complex.ext (by
      simpa only [arg_exp_source] using (show
        Complex.arg (Circle.exp q.2.val.re : ℂ) = Complex.arg (Circle.exp r.2.val.re : ℂ) from
          congrArg (fun t : (Circle × Circle) × ℝ≥0 ↦ Complex.arg t.1.2.val) he))
      (add_right_cancel (by
        simpa only [Real.coe_toNNReal _ (show 0 ≤ q.2.val.im + 1 by linarith),
          Real.coe_toNNReal _ (show 0 ≤ r.2.val.im + 1 by linarith)] using (show
            ((q.2.val.im + 1).toNNReal : ℝ) = ((r.2.val.im + 1).toNNReal : ℝ) from
              congrArg (fun t : (Circle × Circle) × ℝ≥0 ↦ t.2.val) he)))))

private theorem attached_height (z : ℂ) (hz : z ∈ attachedRectangle) : z.re + 1 / 2 ∈ I :=
  ⟨by linarith [(abs_le.mp hz.1).1], by linarith [(abs_le.mp hz.1).2]⟩

private theorem attached_depth (z : ℂ) (hz : z ∈ attachedRectangle) : z.im + 2 ∈ I :=
  ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩

private theorem sourceCollar_attached_injective
    (q r : Circle × (originalRectangle ∪ attachedRectangle : Set ℂ))
    (hq : q.2.val ∈ attachedRectangle) (hr : r.2.val ∈ attachedRectangle)
    (h : sourceCollar p hp q = sourceCollar p hp r) : q = r := by
  have he := (collarInComplement_closed p hp).injective h
  simp only [ContinuousMap.coe_mk, projIcc_of_mem _ (attached_height _ hq),
    projIcc_of_mem _ (attached_depth _ hq), projIcc_of_mem _ (attached_height _ hr),
    projIcc_of_mem _ (attached_depth _ hr)] at he
  exact Prod.ext (congrArg (fun t : (Circle × I) × I ↦ t.1.1) he)
    (Subtype.ext (Complex.ext
      (add_right_cancel (congrArg (fun t : (Circle × I) × I ↦ t.1.2.val) he))
      (add_right_cancel (congrArg (fun t : (Circle × I) × I ↦ t.2.val) he))))

private theorem source_attached_of_lower
    (z : (originalRectangle ∪ attachedRectangle : Set ℂ)) (hz : z.val.im < -1) :
    z.val ∈ attachedRectangle := z.property.resolve_left
      (fun h ↦ not_lt_of_ge (abs_le.mp h.2).1 hz)

private theorem sourceExterior_ne_lowerCollar
    (q r : Circle × (originalRectangle ∪ attachedRectangle : Set ℂ)) (hr : r.2.val.im < -1) :
    sourceExterior p hp δ q ≠ sourceCollar p hp r := by
  intro h
  have ha := source_attached_of_lower r.2 hr
  obtain ⟨s, hs, _⟩ := (collar_exterior_overlap p hp _ _).mp h.symm
  have hd : 1 = r.2.val.im + 2 := by
    simpa only [ContinuousMap.coe_mk, Set.Icc.coe_one,
      projIcc_of_mem _ (attached_depth _ ha)] using
      congrArg (fun t : (Circle × I) × I ↦ t.2.val) hs
  linarith

/-- The complete local source embeds in the actual cut complement.
The overlap of its two rectangles is the original attaching annulus,
with no additional identifications (X l.1445–1451). -/
theorem sourceSection_closed : IsClosedEmbedding (sourceSection p hp δ) := by
  apply (sourceSection p hp δ).continuous.isClosedEmbedding
  intro q r h
  by_cases hq : -1 ≤ q.2.val.im
  · by_cases hr : -1 ≤ r.2.val.im
    · exact sourceExterior_upper_injective p hp δ q r hq hr (by
        simpa only [sourceSection, ContinuousMap.coe_mk, sourceMap, ite_eq_left hq,
          ite_eq_left hr] using h)
    · exact False.elim (sourceExterior_ne_lowerCollar p hp δ q r (not_le.mp hr) (by
        simpa only [sourceSection, ContinuousMap.coe_mk, sourceMap, ite_eq_left hq,
          ite_eq_right hr] using h))
  · by_cases hr : -1 ≤ r.2.val.im
    · exact False.elim (sourceExterior_ne_lowerCollar p hp δ r q (not_le.mp hq) (by
        simpa only [sourceSection, ContinuousMap.coe_mk, sourceMap, ite_eq_left hr,
          ite_eq_right hq] using h.symm))
    · exact sourceCollar_attached_injective p hp q r
        (source_attached_of_lower q.2 (not_le.mp hq))
        (source_attached_of_lower r.2 (not_le.mp hr)) (by
          simpa only [sourceSection, ContinuousMap.coe_mk, sourceMap,
            ite_eq_right hq, ite_eq_right hr] using h)

/-- The original rectangle in the local source, with unchanged
meridian and planar coordinates (X l.1445–1451). -/
def originalSectionCoordinates : C(Circle × originalRectangle,
    Circle × (originalRectangle ∪ attachedRectangle : Set ℂ)) :=
  ⟨fun q ↦ (q.1, ⟨q.2.val, Or.inl q.2.property⟩),
    continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)⟩

/-- On the original rectangle the source map is exactly the original
exterior inclusion in its collar coordinates (X l.1445–1451). -/
@[simp] theorem sourceSection_original (q : Circle × originalRectangle) :
    sourceSection p hp δ (originalSectionCoordinates q) =
      exteriorInComplement p hp (exteriorSection p hp δ q) := by
  change sourceMap p hp δ (q.1, ⟨q.2.val, Or.inl q.2.property⟩) = _
  rw [sourceMap, ite_eq_left (show -1 ≤ q.2.val.im from (abs_le.mp q.2.property.2).1)]
  exact congrArg (fun n : ℝ≥0 ↦ exteriorInComplement p hp
    (scaledKnotBoundaryCollar p hp δ ((q.1, Circle.exp q.2.val.re), n)))
      (Subtype.ext (Real.coe_toNNReal _ (originalNormal_nonneg q.2)))

/-- The whole retained collar is the added rectangle in local
longitude-normal coordinates (X l.1445–1451). -/
def collarSectionCoordinates : C((Circle × I) × I,
    Circle × (originalRectangle ∪ attachedRectangle : Set ℂ)) :=
  ⟨fun q ↦ (q.1.1, ⟨Complex.mk (q.1.2.val - 1 / 2) (q.2.val - 2), Or.inr
    ⟨abs_le.mpr ⟨by linarith [q.1.2.property.1], by linarith [q.1.2.property.2]⟩,
      by linarith [q.2.property.1], by linarith [q.2.property.2]⟩⟩),
    (continuous_fst.comp continuous_fst).prodMk
      ((Complex.equivRealProdCLM.symm.continuous.comp (show Continuous
        (fun q : (Circle × I) × I ↦ (q.1.2.val - 1 / 2, q.2.val - 2)) by
          fun_prop)).subtype_mk _)⟩

/-- The local source includes the entire actual retained collar with
its proved radial coordinates, including both feet (X l.1445–1451). -/
@[simp] theorem sourceSection_collar (q : (Circle × I) × I) :
    sourceSection p hp δ (collarSectionCoordinates q) = collarInComplement p hp q := by
  change sourceMap p hp δ (collarSectionCoordinates q) = _
  have hz : (collarSectionCoordinates q).2.val ∈ attachedRectangle := by
    change |q.1.2.val - 1 / 2| ≤ 1 / 2 ∧ -2 ≤ q.2.val - 2 ∧ q.2.val - 2 ≤ -1
    exact ⟨abs_le.mpr ⟨by linarith [q.1.2.property.1], by linarith [q.1.2.property.2]⟩,
      by linarith [q.2.property.1], by linarith [q.2.property.2]⟩
  rw [sourceMap_on_attached p hp δ _ hz]
  simp only [sourceCollar, collarSectionCoordinates, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, sub_add_cancel, projIcc_of_mem _ q.1.2.property,
    projIcc_of_mem _ q.2.property]

/-- A point of the local source lies in the original exterior exactly
when it is in the original rectangle, with its original coordinates
(X l.1445–1451). -/
theorem sourceSection_eq_exterior_iff
    (q : Circle × (originalRectangle ∪ attachedRectangle : Set ℂ)) (y : Exterior p hp) :
    sourceSection p hp δ q = exteriorInComplement p hp y ↔
      ∃ r : Circle × originalRectangle,
        originalSectionCoordinates r = q ∧ exteriorSection p hp δ r = y := by
  constructor
  · intro h
    by_cases hq : -1 ≤ q.2.val.im
    · have hz : q.2.val ∈ originalRectangle := q.2.property.elim id (fun ha ↦
        ⟨by linarith [ha.1], abs_le.mpr ⟨hq, by linarith [ha.2.2]⟩⟩)
      let r : Circle × originalRectangle := (q.1, ⟨q.2.val, hz⟩)
      exact ⟨r, rfl, (exteriorInComplement_closed p hp).injective
        ((sourceSection_original p hp δ r).symm.trans h)⟩
    · have ha := source_attached_of_lower q.2 (not_le.mp hq)
      have he : sourceCollar p hp q = exteriorInComplement p hp y := by
        simpa only [sourceSection, ContinuousMap.coe_mk, sourceMap, ite_eq_right hq] using h
      obtain ⟨s, hs, _⟩ := (collar_exterior_overlap p hp _ _).mp he
      have hd : 1 = q.2.val.im + 2 := by
        simpa only [ContinuousMap.coe_mk, Set.Icc.coe_one,
          projIcc_of_mem _ (attached_depth _ ha)] using
          congrArg (fun t : (Circle × I) × I ↦ t.2.val) hs
      exact False.elim (by linarith)
  · rintro ⟨r, rfl, rfl⟩
    exact sourceSection_original p hp δ r

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
