import ExoticS4.Paper.Manifold.SatelliteAnnulusComparison
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc

/-! # Drilling the two parallel strands in the marked satellite filling

In X 857–867 the pants product is the part of a long tube left after deleting
two open strand neighborhoods. We realize this deletion inside the meridional
filling of the compact satellite exterior. The complementary longitude interval
opens the knot; its end disks retain the same two holes as the interior slices.
-/

open TauCeti Topology Set CategoryTheory Limits
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.DrilledTube

private abbrev torusIn := TopCat.ofHom SolidTorus.boundaryInclusionContinuousMap
private abbrev boundaryIn (p : ℕ) (hp : Odd p) := TopCat.ofHom (knotBoundary p hp)

variable (p : ℕ) (hp : Odd p)

/-- Restore the solid torus of the satellite along its marked knot boundary (X 857–865, 960–961). -/
abbrev Filling : TopCat := pushout torusIn (boundaryIn p hp)

/-- Restored solid torus in the meridional filling (X 857–865). -/
abbrev fillingTube := pushout.inl torusIn (boundaryIn p hp)
private abbrev outside := pushout.inr torusIn (boundaryIn p hp)
private theorem square : IsPushout torusIn (boundaryIn p hp) (fillingTube p hp) (outside p hp) :=
  IsPushout.of_hasPushout _ _

private theorem torusIn_closed : IsClosedEmbedding torusIn :=
  SolidTorus.isEmbedding_boundaryInclusion.continuous.isClosedEmbedding
    SolidTorus.isEmbedding_boundaryInclusion.injective

instance : T2Space (Filling p hp) :=
  TauCeti.TopCat.t2Space_of_isPushout_of_isClosedEmbedding (square p hp)
    torusIn_closed (knotBoundary_closed p hp)

private theorem tube_closed : IsClosedEmbedding (fillingTube p hp) :=
  TauCeti.TopCat.isClosedEmbedding_of_isPushout (square p hp) (knotBoundary_closed p hp)

private theorem outside_closed : IsClosedEmbedding (outside p hp) :=
  TauCeti.TopCat.isClosedEmbedding_of_isPushout (square p hp).flip torusIn_closed

private theorem tube_eq_outside (x : SolidTorus) (y : Exterior p hp) :
    fillingTube p hp x = outside p hp y ↔
      ∃ q, SolidTorus.boundaryInclusion q = x ∧ knotBoundary p hp q = y :=
  Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
    ((forget TopCat).map_isPushout (square p hp)).isColimit torusIn_closed.injective x y

/-- Inside the retained longitude interval remove the two open normal disks
of radius 1/8, centered at 0 and 1/2 in the unit disk. Inside the complementary
open interval remove the whole open disk to open the knot (X 857–863). -/
def removed : Set SolidTorus :=
  {q | ‖(q.1 : ℂ)‖ < 1 ∧
    (q.2 ∉ range longitudeArc ∨ ‖2 * (q.1 : ℂ)‖ < 1 / 4 ∨ ‖2 * (q.1 : ℂ) - 1‖ < 1 / 4)}

/-- Actual complementary subset of the meridionally filled space. -/
def strandExterior : Set (Filling p hp) := (fillingTube p hp '' removed)ᶜ

private theorem half_mem (x : Pants) : (x.val / 2) ∈ Metric.closedBall (0 : ℂ) 1 := by
  simpa [Metric.mem_closedBall, norm_div, div_le_iff₀] using x.property.2.2

/-- Normal-disk and longitude coordinates of the compact pants product (X 861–867). -/
def pantsCoordinates : C(Pants × I, SolidTorus) :=
  ⟨fun x ↦ (⟨x.1.val / 2, half_mem x.1⟩, longitudeArc x.2),
    ((continuous_subtypeVal.comp continuous_fst).div_const 2).subtype_mk _ |>.prodMk
      (longitudeArc.continuous.comp continuous_snd)⟩

private theorem read_longitude (t : I) :
    Complex.arg (longitudeArc t : ℂ) + 1 / 2 = t.val :=
  (congrArg (fun q : Circle × ℝ × ℝ ↦ q.2.1)
    (annulusTransition_left (q := (1, t.val, 0))
      (abs_lt.mpr ⟨by linarith [t.property.1, Real.pi_gt_three],
        by linarith [t.property.2, Real.pi_gt_three]⟩)))

open scoped Manifold ContDiff in
/-- Smooth coordinates for the pants constituent of the drilled tube and their inverse
on the longitude branch containing the full closed height interval (X 857–867). -/
theorem pantsCoordinates_smooth :
    ContMDiff ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℂ)).prod (𝓡 1)) ∞
        (fun q : ℂ × ℝ ↦ (q.1 / 2, Circle.exp (q.2 - 1 / 2))) ∧
      ContMDiffOn ((𝓘(ℝ, ℂ)).prod (𝓡 1)) ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℂ × Circle ↦ (2 * q.1, Complex.arg (q.2 : ℂ) + 1 / 2))
        {q | |Complex.arg (q.2 : ℂ)| < Real.pi} :=
  have hd : ContDiff ℝ ∞ (fun z : ℂ ↦ z / 2) := contDiff_id.div_const _
  have hm : ContDiff ℝ ∞ (fun z : ℂ ↦ 2 * z) := contDiff_const.mul contDiff_id
  ⟨(hd.contMDiff.comp contMDiff_fst).prodMk <| contMDiff_circleExp.comp
      (contMDiff_snd.sub contMDiff_const),
   fun q h ↦ ((hm.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk <|
      ((contMDiffAt_circle_arg h).comp q contMDiffAt_snd).add contMDiffAt_const).contMDiffWithinAt⟩

/-- Inverting the actual pants coordinates recovers both the point and its height
on the closed strip, including the endpoint charts (X 861–863). -/
theorem read_pantsCoordinates (q : Pants × I) :
    (2 * ((pantsCoordinates q).1 : ℂ), Complex.arg ((pantsCoordinates q).2 : ℂ) + 1 / 2) =
      (q.1.val, q.2.val) :=
  Prod.ext (by change 2 * (q.1.val / 2) = q.1.val; ring) (read_longitude _)

private theorem coordinates_injective : Function.Injective pantsCoordinates := fun _ _ h ↦
  Prod.ext (Subtype.ext (div_left_inj₀ (by norm_num : (2 : ℂ) ≠ 0) |>.mp
    (congrArg (fun q : SolidTorus ↦ (q.1 : ℂ)) h)))
    (Subtype.ext <| (read_longitude _).symm.trans <|
      (congrArg (fun q : SolidTorus ↦ Complex.arg (q.2 : ℂ) + 1 / 2) h).trans (read_longitude _))

private theorem coordinates_not_removed (x : Pants × I) : pantsCoordinates x ∉ removed :=
  fun h ↦ h.2.elim (fun hn ↦ hn ⟨x.2, rfl⟩) (fun hh ↦
    have e : 2 * ((pantsCoordinates x).1 : ℂ) = x.1 := by change 2 * (x.1.val / 2) = _; ring
    (e ▸ hh).elim (not_lt.mpr x.1.property.1) (not_lt.mpr x.1.property.2.1))

private theorem boundary_not_removed (q : Circle × Circle) :
    SolidTorus.boundaryInclusion q ∉ removed := fun h ↦
  (Circle.norm_coe q.1).not_lt h.1

private theorem of_interior (q : SolidTorus) (hi : ‖(q.1 : ℂ)‖ < 1) (hr : q ∉ removed) :
    q ∈ range pantsCoordinates :=
  have h : q.2 ∈ range longitudeArc ∧
      1 / 4 ≤ ‖2 * (q.1 : ℂ)‖ ∧ 1 / 4 ≤ ‖2 * (q.1 : ℂ) - 1‖ := by
    simpa only [removed, mem_ofPred_eq, hi, true_and, not_or, not_not, not_lt] using hr
  let ⟨t, ht⟩ := h.1
  have hb : ‖2 * (q.1 : ℂ)‖ ≤ 2 := by
    simpa [norm_mul] using (mul_le_mul_of_nonneg_left hi.le (by norm_num : (0 : ℝ) ≤ 2))
  ⟨(⟨2 * (q.1 : ℂ), h.2.1, h.2.2, hb⟩, t),
    Prod.ext (Subtype.ext (by change 2 * (q.1 : ℂ) / 2 = _; ring)) ht⟩

/-- The surviving pants product mapped into the actual drilled subset (X 861–863). -/
def pants : C(Pants × I, strandExterior p hp) :=
  ((fillingTube p hp).hom.comp pantsCoordinates).codRestrict _ fun x ⟨_, hq, he⟩ ↦
    coordinates_not_removed x ((tube_closed p hp).injective he ▸ hq)

/-- The original exterior survives the drilling, including its whole marked torus. -/
def exterior : C(Exterior p hp, strandExterior p hp) :=
  (outside p hp).hom.codRestrict _ fun y ⟨q, hq, he⟩ ↦
    let ⟨b, hb, _⟩ := (tube_eq_outside p hp q y).mp he
    boundary_not_removed b (hb ▸ hq)

/-- Every point in the drilled subset comes from the indicated pants or knot exterior. -/
theorem covers : range (pants p hp) ∪ range (exterior p hp) = univ :=
  eq_univ_iff_forall.mpr fun x ↦
    have all := eq_univ_iff_forall.mp
      (TauCeti.TopCat.range_union_range_of_isPushout (square p hp)) x.val
    all.elim (fun ⟨q, hq⟩ ↦
      ((mem_closedBall_zero_iff.mp q.1.property).lt_or_eq).elim
        (fun hi ↦
          let ⟨v, hv⟩ := of_interior q hi (fun hr ↦ x.property ⟨q, hr, hq⟩)
          Or.inl ⟨v, Subtype.ext ((congrArg (fillingTube p hp) hv).trans hq)⟩)
        (fun hb ↦
          let ⟨c, hc⟩ := (SolidTorus.range_boundaryInclusion.symm ▸ hb :
            q ∈ range SolidTorus.boundaryInclusion)
          Or.inr ⟨knotBoundary p hp c, Subtype.ext
            (((square p hp).w_apply c).symm.trans ((congrArg (fillingTube p hp) hc).trans hq))⟩))
      (fun ⟨y, hy⟩ ↦ Or.inr ⟨y, Subtype.ext hy⟩)

private theorem coordinates_cuff (q : Circle × I) :
    pantsCoordinates (pantsAnnulus q) = SolidTorus.boundaryInclusion (q.1, longitudeArc q.2) :=
  Prod.ext (Subtype.ext (by change 2 * (q.1 : ℂ) / 2 = (q.1 : ℂ); ring)) rfl

/-- The intersection sees exactly the meridian angle and the same longitude height,
including both exposed end circles (X 861–867). -/
theorem overlap (x : Pants × I) (y : Exterior p hp) :
    pants p hp x = exterior p hp y ↔
      ∃ q : Circle × I, pantsAnnulus q = x ∧ meridionalAnnulus p hp q = y :=
  ⟨fun he ↦
    let ⟨b, hb, hy⟩ := (tube_eq_outside p hp _ _).mp (congrArg Subtype.val he)
    have hb₂ : b.2 = longitudeArc x.2 := congrArg Prod.snd hb
    have htor : (b.1, longitudeArc x.2) = b := Prod.ext rfl hb₂.symm
    ⟨(b.1, x.2), coordinates_injective (((coordinates_cuff _).trans
      (congrArg SolidTorus.boundaryInclusion htor)).trans hb),
      (congrArg (knotBoundary p hp) htor).trans hy⟩,
   fun ⟨q, hx, hy⟩ ↦ Subtype.ext <| (tube_eq_outside p hp _ _).mpr
     ⟨(q.1, longitudeArc q.2), (coordinates_cuff q).symm.trans (congrArg pantsCoordinates hx), hy⟩⟩

theorem pants_closed : IsClosedEmbedding (pants p hp) :=
  (pants p hp).continuous.isClosedEmbedding fun _ _ h ↦
    coordinates_injective ((tube_closed p hp).injective (congrArg Subtype.val h))

theorem exterior_closed : IsClosedEmbedding (exterior p hp) :=
  (exterior p hp).continuous.isClosedEmbedding fun _ _ h ↦
    (outside_closed p hp).injective (congrArg Subtype.val h)

private theorem drilledSquare : IsPushout (TopCat.ofHom pantsAnnulus)
    (TopCat.ofHom (meridionalAnnulus p hp)) (TopCat.ofHom (pants p hp))
    (TopCat.ofHom (exterior p hp)) :=
  IsPushout.of_isClosedEmbedding_of_range_union_range
    (TopCat.ext fun q ↦ (overlap p hp _ _).mpr ⟨q, rfl, rfl⟩)
    (pants_closed p hp) (exterior_closed p hp) (covers p hp)
    (fun x y ↦ (overlap p hp x y).mp)

/-- The compact pushout (2.6) is the drilled subset in the marked filling,
with both constituent maps fixed (X 857–867). -/
def comparison : Bar p hp ≃ₜ strandExterior p hp :=
  TopCat.homeoOfIso (drilledSquare p hp).isoPushout.symm

theorem comparison_pants (x : Pants × I) :
    comparison p hp (fromPants p hp x) = pants p hp x :=
  ConcreteCategory.congr_hom (drilledSquare p hp).inl_isoPushout_inv x

theorem comparison_exterior (y : Exterior p hp) :
    comparison p hp (fromExterior p hp y) = exterior p hp y :=
  ConcreteCategory.congr_hom (drilledSquare p hp).inr_isoPushout_inv y

section Pattern

open FourPlat

/-- The actual complement in the four-plat sphere of the crossing-circle open tube,
before inserting the companion at X 951–961. -/
abbrev Pattern := ↥(knotExterior (Φ := crossingTube))

/-- The half-radius tube of the four-plat component `D(0)` in the original sphere. -/
abbrev knotTube := tubes 0 ∘ SolidTorus.halve

theorem knotTube_isNeighborhood : IsSolidTorusNeighborhood (link 0) knotTube :=
  tubes_isNeighborhood.comp_halve.neighborhood 0

private def tubeInPattern : C(SolidTorus, Pattern) :=
  ⟨fun q ↦ ⟨knotTube q, fun ⟨v, _, he⟩ ↦
    Set.disjoint_left.mp (tubes_isNeighborhood.comp_halve.pairwiseDisjoint_range
      (by decide : (0 : Fin 2) ≠ 1)) ⟨q, rfl⟩ ⟨v, he⟩⟩,
    (tubes_isNeighborhood.comp_halve.neighborhood 0).isClosedEmbedding.continuous.subtype_mk _⟩

private def linkInPattern : C(FourPlat.Exterior, Pattern) :=
  ContinuousMap.inclusion (fun _ h ↦ (mem_linkExterior.mp h) 1)

private theorem patternSquare : IsPushout torusIn (TopCat.ofHom (boundaryMap 0))
    (TopCat.ofHom tubeInPattern) (TopCat.ofHom linkInPattern) :=
  open Classical in
  IsPushout.of_isClosedEmbedding_of_range_union_range (TopCat.ext fun _ ↦ rfl)
    (tubeInPattern.continuous.isClosedEmbedding fun _ _ he ↦
      (tubes_isNeighborhood.comp_halve.neighborhood 0).isClosedEmbedding.injective
        (congrArg Subtype.val he))
    (linkInPattern.continuous.isClosedEmbedding fun _ _ he ↦
      Subtype.ext (congrArg (fun x : Pattern ↦ x.val) he))
    (eq_univ_iff_forall.mpr fun x ↦
      if h : x.val ∈ knotExterior (Φ := knotTube) then
        Or.inr ⟨⟨x.val, mem_linkExterior.mpr (Fin.forall_fin_two.mpr ⟨h, x.property⟩)⟩, rfl⟩
      else
        let ⟨v, _, hv⟩ := not_not.mp h
        Or.inl ⟨v, Subtype.ext hv⟩)
    (fun v y he ↦
      have hy : y.val ∉ knotTube '' {q : SolidTorus | ‖(q.1 : ℂ)‖ < 1} :=
        (mem_linkExterior.mp y.property) 0
      have hr := (mem_closedBall_zero_iff.mp v.1.property).eq_of_not_lt
        (fun h ↦ hy ⟨v, h, congrArg Subtype.val he⟩)
      let ⟨b, hb⟩ := (SolidTorus.range_boundaryInclusion.symm ▸ hr :
        v ∈ range SolidTorus.boundaryInclusion)
      ⟨b, hb, Subtype.ext ((congrArg knotTube hb).trans (congrArg Subtype.val he))⟩)

/-- Put the companion back on the physical crossing-circle exterior. -/
abbrev Infected : TopCat :=
  pushout (TopCat.ofHom crossingBoundary ≫ TopCat.ofHom linkInPattern)
    (TopCat.ofHom (companionBoundary p hp))

private abbrev glueCross := TopCat.ofHom crossingBoundary
private abbrev glueComp := TopCat.ofHom (companionBoundary p hp)
private abbrev patternIn := pushout.inl (glueCross ≫ TopCat.ofHom linkInPattern) (glueComp p hp)
private abbrev compIn := pushout.inr (glueCross ≫ TopCat.ofHom linkInPattern) (glueComp p hp)

private theorem restoredSquare :
    IsPushout (glueCross ≫ pushout.inr torusIn (TopCat.ofHom (boundaryMap 0))) (glueComp p hp)
      (patternSquare.isoPushout.inv ≫ patternIn p hp) (compIn p hp) :=
  (IsPushout.of_hasPushout (glueCross ≫ TopCat.ofHom linkInPattern) (glueComp p hp)).of_iso
    (Iso.refl _) patternSquare.isoPushout (Iso.refl _) (Iso.refl _)
    (by simp [Category.assoc, patternSquare.inr_isoPushout_hom]) (by simp) (by simp) (by simp)

private abbrev fillingAssoc :=
  pushoutAssoc torusIn (TopCat.ofHom (boundaryMap 0)) glueCross (glueComp p hp)

/-- Meridional filling restores the actual four-plat knot tube and leaves precisely
the crossing-circle surgery with the specified companion (X 951–961). -/
def infectionComparison : Infected p hp ≃ₜ Filling p hp :=
  TopCat.homeoOfIso ((restoredSquare p hp).isoPushout ≪≫ fillingAssoc p hp)

instance : T2Space (Infected p hp) := (infectionComparison p hp).isEmbedding.t2Space

/-- Long-tube coordinates inside the infection of the four-plat sphere. -/
def physicalTube : C(SolidTorus, Infected p hp) := (patternIn p hp).hom.comp tubeInPattern

theorem infectionComparison_tube (q : SolidTorus) :
    infectionComparison p hp (physicalTube p hp q) = fillingTube p hp q :=
  let e := (restoredSquare p hp).isoPushout
  have ht : TopCat.ofHom tubeInPattern ≫ patternIn p hp ≫ e.hom =
      pushout.inl _ _ ≫ pushout.inl _ _ := by
    rw [← patternSquare.inl_isoPushout_inv, Category.assoc, ← Category.assoc
      patternSquare.isoPushout.inv, (restoredSquare p hp).inl_isoPushout_hom]
  ConcreteCategory.congr_hom ((congrArg (fun f ↦ f ≫ (fillingAssoc p hp).hom) ht).trans
    ((Category.assoc _ _ _).trans (inl_inl_pushoutAssoc_hom _ _ _ _))) q

/-- The complement defined using the actual knot tube in the four-plat pattern,
with the companion already attached. -/
def physicalExterior : Set (Infected p hp) := (physicalTube p hp '' removed)ᶜ

/-- Restrict the ambient comparison to the two drilled exteriors. -/
def drilledComparison : physicalExterior p hp ≃ₜ strandExterior p hp :=
  (infectionComparison p hp).subtype fun _ ↦ not_congr
    ⟨fun ⟨q, hq, he⟩ ↦ ⟨q, hq, (infectionComparison_tube p hp q).symm.trans
      (congrArg (infectionComparison p hp) he)⟩,
     fun ⟨q, hq, he⟩ ↦ ⟨q, hq, (infectionComparison p hp).injective
       ((infectionComparison_tube p hp q).trans he)⟩⟩

/-- Compact satellite bar realized as a subset of the infection of the four-plat sphere. -/
def physicalBar : Bar p hp ≃ₜ physicalExterior p hp :=
  (comparison p hp).trans (drilledComparison p hp).symm

/-- The realization sends the pants to their specified normal disk and height
coordinates in the actual four-plat tube (X 857–867). -/
theorem physicalBar_pants (q : Pants × I) :
    (physicalBar p hp (fromPants p hp q)).val = physicalTube p hp (pantsCoordinates q) :=
  (infectionComparison p hp).injective <|
    ((congrArg (fun z : strandExterior p hp ↦ z.val)
      ((drilledComparison p hp).apply_symm_apply (comparison p hp (fromPants p hp q)))).trans
      (congrArg Subtype.val (comparison_pants p hp q))).trans
      (infectionComparison_tube p hp _).symm

/-- The band co-core occupies the stated tube block, before rounding or routing
the handle feet onto a splitting surface (X 1445–1450). -/
theorem physicalBar_band (q : I × I × BandDisk.Normal) :
    (physicalBar p hp (BandDisk.thickening p hp q)).val =
      physicalTube p hp (pantsCoordinates (BandDisk.pantsBlock q)) :=
  physicalBar_pants p hp _

/-- A placement of the drilled three-dimensional factor with the indicated image suffices
for the constituent cover used by `bandInCut_spec` (X 649–656, 857–867). -/
def placedCover {H : CollaredGenusTwoEnd} (f : C(physicalExterior p hp, H.carrier))
    (hf : IsEmbedding f) (hpiece : range f = H.closedPiece) : AnnulusCover p hp H :=
  let e := (drilledComparison p hp).symm.trans (hf.toHomeomorph.trans (Homeomorph.setCongr hpiece))
  { pants := e.toContinuousMap.comp (pants p hp)
    exterior := e.toContinuousMap.comp (exterior p hp)
    pants_injective := e.injective.comp (pants_closed p hp).injective
    exterior_injective := e.injective.comp (exterior_closed p hp).injective
    covers := eq_univ_iff_forall.mpr fun x ↦
      (eq_univ_iff_forall.mp (covers p hp) (e.symm x)).elim
        (fun ⟨q, hq⟩ ↦ Or.inl ⟨q, e.toEquiv.eq_symm_apply.mp hq⟩)
        (fun ⟨y, hy⟩ ↦ Or.inr ⟨y, e.toEquiv.eq_symm_apply.mp hy⟩)
    overlap := fun x y ↦ e.injective.eq_iff.trans (overlap p hp x y) }

open Characters.DetectionPrimes in
/-- On the ordered detector, the band used by `bandInCut_spec` is the image of the
explicit physical block under the supplied three-dimensional placement and the sphere's
own product embedding (X 652–656, 1445–1450). -/
theorem detector_band (S : KnotBarSphere bar03 bar12)
    (f : C(physicalExterior bar03 (show Odd bar03 from ⟨139523, rfl⟩),
      (S.placedBar 0).marked.space.carrier))
    (hf : IsEmbedding f) (hpiece : range f = (S.placedBar 0).marked.space.closedPiece)
    (z : Circle) (q : I × I × BandDisk.Normal) :
    AnnulusCover.bandInCut S (placedCover _ _ f hf hpiece) (z, q) =
      (S.placedBar 0).place (z, f (physicalBar bar03 _ (BandDisk.thickening bar03 _ q))) :=
  congrArg (fun x ↦ (S.placedBar 0).place (z, x)) <|
    (congrArg Subtype.val ((placedCover _ _ f hf hpiece).comparison_pants
      (BandDisk.pantsBlock q))).trans <|
      congrArg (fun x ↦ f ((drilledComparison bar03 _).symm x))
        (comparison_pants bar03 _ (BandDisk.pantsBlock q)).symm

/-- The entire meridional annulus on the physical drilled bar, including its end cuffs. -/
def physicalAnnulus : C(Circle × I, physicalExterior p hp) :=
  (physicalBar p hp).toContinuousMap.comp ((fromPants p hp).hom.comp pantsAnnulus)

/-- Include a compact pants slice at its specified product height (X 861–868). -/
def physicalSlice (t : I) : C(Pants, physicalExterior p hp) :=
  (physicalBar p hp).toContinuousMap.comp <| (fromPants p hp).hom.comp
    ⟨fun x ↦ (x, t), continuous_id.prodMk continuous_const⟩

/-- Following the annular strip between any two levels preserves the
positive meridian as the based product of the same two pants generators (X 864–867,
1445–1450). The access path can also move in the angular direction. -/
theorem meridian_transport_from {s t : I} (γ : Path ((1 : Circle), s) (1, t)) :
    PathGroup.conjPath (γ.map (physicalAnnulus p hp).continuous)
        (PathGroup.map (physicalAnnulus p hp) _ (pathClass (circleFiberAt (1, t)))) =
      let f := physicalSlice p hp s
      PathGroup.map f _ innerMeridianOne * PathGroup.map f _ innerMeridianZero := by
  rw [← PathGroup.map_conjPath, conjPath_circleFiberAt]
  dsimp only
  rw [← map_mul, ← outerCuff_eq_innerMeridians, PathGroup.map_pathClass, PathGroup.map_pathClass]
  exact congrArg pathClass (Path.ext (funext fun u ↦ congrArg (fun z : Circle ↦
    physicalAnnulus p hp (z, s)) (mul_one (Circle.expLoop u))))

private abbrev middle : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The meridian can be based in the middle pants (X 864–867). -/
theorem meridian_transport {t : I} (γ : Path ((1 : Circle), middle) (1, t)) :
    PathGroup.conjPath (γ.map (physicalAnnulus p hp).continuous)
        (PathGroup.map (physicalAnnulus p hp) _ (pathClass (circleFiberAt (1, t)))) =
      let f := (physicalBar p hp).toContinuousMap.comp (fromMiddlePants p hp)
      PathGroup.map f _ innerMeridianOne * PathGroup.map f _ innerMeridianZero :=
  meridian_transport_from p hp γ

/-- Transport between the two end pants along a single outer-cuff whisker
preserves every based pants word, in particular both inner meridians (X 864–879). -/
theorem pants_word_transport {s t : I} (γ : Path s t) (g : PathGroup Pants (outerCuff 1)) :
    let F := (physicalBar p hp).toContinuousMap.comp (fromPants p hp).hom
    PathGroup.conjPath (((Path.refl (outerCuff 1)).prod γ).map F.continuous)
      (PathGroup.map (physicalSlice p hp t) _ g) = PathGroup.map (physicalSlice p hp s) _ g := by
  obtain ⟨δ, rfl⟩ := pathClass_surjective _ g
  simp only [PathGroup.map_pathClass]
  exact conjPath_eq_of_homotopic <| homotopic_of_square
    (((physicalBar p hp).toContinuousMap.comp (fromPants p hp).hom).comp
      (δ.toContinuousMap.prodMap γ.toContinuousMap)) _ _ _ _
    (fun _ ↦ congrArg (fun h ↦ physicalSlice p hp h _) γ.source.symm)
    (fun _ ↦ congrArg (fun x ↦ physicalSlice p hp _ x) δ.target.symm)
    (fun _ ↦ congrArg (fun x ↦ physicalSlice p hp _ x) δ.source.symm)
    (fun _ ↦ congrArg (fun h ↦ physicalSlice p hp h _) γ.target.symm)

/-- The remaining satellite torus, with its raw meridian and longitude coordinates. -/
def physicalTorus : C(Circle × Circle, physicalExterior p hp) :=
  (physicalBar p hp).toContinuousMap.comp <| (fromExterior p hp).hom.comp (knotBoundary p hp)

theorem physicalAnnulus_eq_torus (θ : Circle) (t : I) :
    physicalAnnulus p hp (θ, t) = physicalTorus p hp (θ, longitudeArc t) :=
  congrArg (physicalBar p hp) ((bar_identify_iff p hp _ _).mpr ⟨(θ, t), rfl, rfl⟩)

theorem physicalTorus_closed : IsClosedEmbedding (physicalTorus p hp) :=
  (physicalBar p hp).isClosedEmbedding.comp ((fromExterior_closed p hp).comp
    (knotBoundary_closed p hp))

private def angles : C(ℝ × ℝ, Circle × Circle) :=
  ⟨fun q ↦ (Circle.exp q.1, Circle.exp q.2), by fun_prop⟩

private def insideLift : Path ((0 : ℝ), -(1 / 2 : ℝ)) (0, 1 / 2) where
  toFun t := (0, t.val - 1 / 2)
  continuous_toFun := continuous_const.prodMk (continuous_subtypeVal.sub continuous_const)
  source' := by norm_num
  target' := by norm_num

private def outsideLift (n : ℤ) :
    Path ((0 : ℝ), (1 / 2 : ℝ)) (n * (2 * Real.pi), -(1 / 2) + 2 * Real.pi) where
  toFun t := (n * (2 * Real.pi) * t.val, 1 / 2 + (2 * Real.pi - 1) * t.val)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp; ring

/-- The outside spanning arc in X 869–873, with meridional winding `n`. -/
def spanningArc (n : ℤ) := ((outsideLift n).map angles.continuous).map
  (physicalTorus p hp).continuous

theorem spanningArc_embedded (n : ℤ) : IsClosedEmbedding (spanningArc p hp n) :=
  (spanningArc p hp n).continuous.isClosedEmbedding fun x y he ↦
    have hl := congrArg Prod.snd ((physicalTorus_closed p hp).injective he)
    have hpos : 0 < 2 * Real.pi - 1 := by linarith [Real.pi_gt_three]
    have bounds (t : I) : 1 / 2 + (2 * Real.pi - 1) * t.val ∈
        Set.Icc (1 / 2 : ℝ) (-(1 / 2) + 2 * Real.pi) :=
      ⟨by linarith [mul_nonneg hpos.le t.property.1],
        by linarith [mul_le_mul_of_nonneg_left t.property.2 hpos.le]⟩
    have eq := Circle.exp_injOn_Icc (by linarith : -(1 / 2 : ℝ) + 2 * Real.pi - 1 / 2 <
      2 * Real.pi) (bounds x) (bounds y) hl
    Subtype.ext (mul_left_cancel₀ hpos.ne' (add_left_cancel eq))

/-- Only the two endpoint circles of the outside annulus meet the retained pants.
The interior of this spanning arc misses the entire pants constituent (X 869–873). -/
theorem spanningArc_interior (n : ℤ) {t : I} (h₀ : 0 < t.val) (h₁ : t.val < 1)
    (q : Pants × I) : physicalBar p hp (fromPants p hp q) ≠ spanningArc p hp n t := fun he ↦
  let ⟨b, _, hb⟩ := (bar_identify_iff p hp _ _).mp ((physicalBar p hp).injective he)
  have e := congrArg Prod.snd ((knotBoundary_closed p hp).injective hb)
  have hpos : 0 < 2 * Real.pi - 1 := by linarith [Real.pi_gt_three]
  have hlo : 1 / 2 < 1 / 2 + (2 * Real.pi - 1) * t.val := by
    linarith [mul_pos hpos h₀]
  have hhi : 1 / 2 + (2 * Real.pi - 1) * t.val < -(1 / 2) + 2 * Real.pi := by
    linarith [mul_lt_mul_of_pos_left h₁ hpos]
  have h := Circle.exp_injOn_Ico (a := -(1 / 2)) (b := -(1 / 2) + 2 * Real.pi) (by linarith)
    (x₁ := b.2.val - 1 / 2) ⟨by linarith [b.2.property.1], by linarith [b.2.property.2]⟩
    (x₂ := 1 / 2 + (2 * Real.pi - 1) * t.val) ⟨by linarith, hhi⟩ e
  by linarith [b.2.property.2]

private theorem closeLift (n : ℤ) :
    angles (n * (2 * Real.pi), -(1 / 2) + 2 * Real.pi) = angles (0, -(1 / 2)) :=
  Prod.ext ((Circle.exp_int_mul_two_pi n).trans Circle.exp_zero.symm) (Circle.exp_add_two_pi _)

/-- The two ends are the same marked angle at the two pants levels. -/
theorem spanningArc_ends (n : ℤ) :
    spanningArc p hp n 0 = physicalAnnulus p hp (1, 1) ∧
      spanningArc p hp n 1 = physicalAnnulus p hp (1, 0) :=
  have h₁ : angles (0, 1 / 2) = (1, longitudeArc 1) :=
    Prod.ext Circle.exp_zero (by change Circle.exp (1 / 2) = Circle.exp (1 - 1 / 2); norm_num)
  have h₀ : angles (0, -(1 / 2)) = (1, longitudeArc 0) :=
    Prod.ext Circle.exp_zero (by change Circle.exp (-(1 / 2)) = Circle.exp (0 - 1 / 2); simp)
  ⟨(spanningArc p hp n).source.trans ((congrArg (physicalTorus p hp) h₁).trans
      (physicalAnnulus_eq_torus p hp 1 1).symm),
   (spanningArc p hp n).target.trans ((congrArg (physicalTorus p hp) ((closeLift n).trans h₀)).trans
      (physicalAnnulus_eq_torus p hp 1 0).symm)⟩

/-- The outside spanning arc closed along the longitudinal segment of the tube, in
the parametrizing torus. The initial leg stays at meridian angle zero (X 870–873). -/
def closingLoop (n : ℤ) : Path (angles (0, -(1 / 2))) (angles (0, -(1 / 2))) :=
  (((insideLift.trans (outsideLift n)).map angles.continuous)).cast rfl (closeLift n).symm

/-- The closed comparison path has peripheral slope `(n,1)` with the indicated
orientation, allowing the spanning arc to realize the required longitude correction
(X 870–879). -/
theorem closingLoop_degrees (n : ℤ) :
    Circle.degree ((closingLoop n).map continuous_fst) = n ∧
      Circle.degree ((closingLoop n).map continuous_snd) = 1 :=
  let γ := insideLift.trans (outsideLift n)
  ⟨Circle.degree_eq_of_sub_eq _ (continuous_fst.comp γ.continuous) (fun _ ↦ rfl)
      (by simp only [Function.comp_apply, Path.target, Path.source, sub_zero]),
   Circle.degree_eq_of_sub_eq _ (continuous_snd.comp γ.continuous) (fun _ ↦ rfl)
      (by simp only [Function.comp_apply, Path.target, Path.source, Int.cast_one]; ring)⟩

private abbrev sphereH₁ :=
  isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four (ModuleCat.of ℤ ℤ)
private abbrev sphereH₂ :=
  isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four (ModuleCat.of ℤ ℤ)

/-- The winding of the outside arc selecting the preferred longitude of the four-plat
component in its raw tube coordinates (X 871–873, 960–961). -/
def longitudeWinding : ℤ := -knotTube_isNeighborhood.framingNumber sphereH₁ sphereH₂

/-- Closing the chosen arc gives the preferred longitude class of `D(0)` in
the actual original component's frontier basis (X 871–879, 960–961). -/
theorem closingLoop_preferred :
    FramedBoundaryTorus.torusCurveClass knotTube_isNeighborhood.exteriorFrontierHomeomorph
      (Circle.degree ((closingLoop longitudeWinding).map continuous_fst))
      (Circle.degree ((closingLoop longitudeWinding).map continuous_snd)) =
        (knotTube_isNeighborhood.preferredFramedBoundaryTorus sphereH₁ sphereH₂).basis 1 := by
  apply knotTube_isNeighborhood.framedBoundaryTorus.coord.injective
  simp [(closingLoop_degrees _).1, (closingLoop_degrees _).2, longitudeWinding,
    IsSolidTorusNeighborhood.framedBoundaryTorus]

end Pattern

end ExoticS4.KnotBar.Satellite.MarkedSatellite.DrilledTube
