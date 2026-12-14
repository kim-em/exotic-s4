module

public import ExoticS4.Lib.Movie.FoamCupBoundary
public import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Planar placements of the cup and cap

The actual product extensions of planar placements act on the embedded
disks and their complete product collars. Disjoint input disks give
disjoint placed cups and caps, including their boundary circles
(BHPW l.597–627). These are geometric statements before local relations.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamCupModel

open ExoticS4.Gl2.Blanchet Set Function Topology
open scoped Manifold ContDiff

/-- The cup extension, using the product model on the thickened plane,
is smooth (BHPW l.597–620). -/
theorem contMDiff_parametrization_product :
    ContMDiff 𝓘(ℝ, DiskPlane) (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ)) ∞ parametrization := by
  exact ((contDiff_radialScale.comp (contDiff_norm_sq ℝ)).smul contDiff_id).contMDiff.prodMk
    ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const 4).contMDiff

/-- The cup retraction is smooth in the same product coordinates
(BHPW l.597–620). -/
theorem contMDiff_retract_product :
    ContMDiff (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ)) 𝓘(ℝ, DiskPlane) ∞ retract := by
  exact ((((contDiff_radialDenominator.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 3)).sqrt
      (fun t => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
        (one_le_radialDenominator _)).ne')).contMDiff).comp contMDiff_snd).smul contMDiff_fst

/-- The embedded cup extension in the product coordinates used by the
specified planar placements (BHPW l.597–620). -/
def cupEmbedding : TauCeti.SmoothEmbedding 𝓘(ℝ, DiskPlane)
    (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ)) ∞ DiskPlane (DiskPlane × ℝ) :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding parametrization
    (contMDiff_parametrization_product.isSmoothEmbedding_of_leftInverse (by simp)
      (contMDiff_retract_product.of_le (by simp)) leftInverse_retract)

/-- A prescribed planar placement acts on the full smooth cup extension
(BHPW l.597–620). -/
def placedCupEmbedding (p : DiskPlacement) : TauCeti.SmoothEmbedding 𝓘(ℝ, DiskPlane)
    (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ)) ∞ DiskPlane (DiskPlane × ℝ) :=
  cupEmbedding.transLocalDiffeomorph p.product
    (s := univ) (fun _ _ => p.product.isLocalDiffeomorph rfl (by simp) _)
    (p.product.isEmbedding.comp IsEmbedding.subtypeVal) (subset_univ _)

/-- Placement retains every point of the specified disk parametrization
and its original height (BHPW l.597–620). -/
@[simp] theorem placedCupEmbedding_apply (p : DiskPlacement) (x : DiskPlane) :
    placedCupEmbedding p x = p.product (parametrization x) := by
  simp only [placedCupEmbedding, TauCeti.SmoothEmbedding.transLocalDiffeomorph_apply,
    cupEmbedding, TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply]

/-- The full placed cup is parametrized by the same closed source disk
(BHPW l.597–620). -/
theorem range_placedCup (p : DiskPlacement) :
    range (fun x : Source => placedCupEmbedding p x) = p.place cup := by
  simp only [placedCupEmbedding_apply, DiskPlacement.place, cup, ← range_comp,
    diskParametrization, Function.comp_def]

/-- The placed closed disk remains a closed embedding including its
marked circular boundary (BHPW l.597–620). -/
theorem isClosedEmbedding_placedCup (p : DiskPlacement) :
    IsClosedEmbedding (fun x : Source => placedCupEmbedding p x) := by
  exact ((placedCupEmbedding p).isEmbedding.continuous.comp continuous_subtypeVal).isClosedEmbedding
    ((placedCupEmbedding p).isEmbedding.injective.comp Subtype.val_injective)

/-- The cup's incoming and outgoing product collars survive planar
placement with the same positive width (BHPW l.597–620). -/
theorem hasProductEnds_placedCup (p : DiskPlacement) :
    DiskPlacement.HasProductEnds (p.place cup) ∅ (p '' circleTangle.carrier) (1 / 8) := by
  simpa only [image_empty] using hasProductEnds_cup_tangle.place p

/-- The cap's exchanged chronological markings survive the same planar
placement (BHPW (2.20), l.621–627). -/
theorem hasProductEnds_placedCap (p : DiskPlacement) :
    DiskPlacement.HasProductEnds (p.place cap) (p '' circleTangle.carrier) ∅ (1 / 8) := by
  simpa only [image_empty] using hasProductEnds_cap_tangle.place p

/-- The entire placed cap is the reflection of the entire placed cup
(BHPW (2.20), l.621–627). -/
theorem place_cap (p : DiskPlacement) :
    p.place cap = DiskPlacement.reflect '' p.place cup := by
  change p.place (DiskPlacement.reflect '' cup) = DiskPlacement.reflect '' p.place cup
  exact p.place_reflect cup

/-- Each placed cup stays in the required thickened output disk
(BHPW l.597–620). -/
theorem placedCup_subset (p : DiskPlacement) :
    p.place cup ⊆ DiskPlacement.cylinder webDisk (1 / 4) 1 := by
  rintro z ⟨x, hx, rfl⟩
  rw [DiskPlacement.product_apply]
  exact ⟨p.mapsTo_disk (cup_subset hx).1, (cup_subset hx).2⟩

/-- Disjoint input disks give disjoint entire cup surfaces, including
all their marked boundary circles (BHPW l.597–620). -/
theorem disjoint_placedCups {p q : DiskPlacement}
    (h : Disjoint (p '' webDisk) (q '' webDisk)) : Disjoint (p.place cup) (q.place cup) :=
  DiskPlacement.disjoint_placed h (fun _ hx => (cup_subset hx).1)
    (fun _ hx => (cup_subset hx).1)

/-- Vertical reflection is smooth in the fixed product coordinates
(BHPW (2.20), l.621–627). -/
theorem contMDiff_reflect_product :
    ContMDiff (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ)) (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ)) ∞
      DiskPlacement.reflect :=
  contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)

/-- Vertical reflection is a smooth embedding in the product coordinates
used for planar placement (BHPW (2.20), l.621–627). -/
def reflectionEmbedding : TauCeti.SmoothEmbedding (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ))
    (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ)) ∞ (DiskPlane × ℝ) (DiskPlane × ℝ) :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding DiskPlacement.reflect
    (contMDiff_reflect_product.isSmoothEmbedding_of_leftInverse (by simp)
      (contMDiff_reflect_product.of_le (by simp)) DiskPlacement.reflect_involutive)

/-- The actual placed cap is smoothly embedded by reflecting the entire
placed cup extension (BHPW (2.20), l.621–627). -/
def placedCapEmbedding (p : DiskPlacement) : TauCeti.SmoothEmbedding 𝓘(ℝ, DiskPlane)
    (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ)) ∞ DiskPlane (DiskPlane × ℝ) :=
  (placedCupEmbedding p).transLocalDiffeomorph reflectionEmbedding
    (s := univ) (fun _ _ => reflectionEmbedding.isLocalDiffeomorph rfl (by simp) _)
    (reflectionEmbedding.isEmbedding.comp IsEmbedding.subtypeVal) (subset_univ _)

/-- Every point of the placed cap has exactly the reflected height of
the corresponding placed cup point (BHPW (2.20), l.621–627). -/
@[simp] theorem placedCapEmbedding_apply (p : DiskPlacement) (x : DiskPlane) :
    placedCapEmbedding p x = DiskPlacement.reflect (placedCupEmbedding p x) := by
  simp only [placedCapEmbedding, TauCeti.SmoothEmbedding.transLocalDiffeomorph_apply,
    reflectionEmbedding, TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply]

/-- The closed source disk covers the entire placed cap
(BHPW (2.20), l.621–627). -/
theorem range_placedCap (p : DiskPlacement) :
    range (fun x : Source => placedCapEmbedding p x) = p.place cap := by
  simpa only [placedCapEmbedding_apply, Function.comp_def] using
    (range_comp DiskPlacement.reflect (fun x : Source => placedCupEmbedding p x)).trans
      ((congrArg (Set.image DiskPlacement.reflect) (range_placedCup p)).trans (place_cap p).symm)

/-- The placed cap includes its whole embedded incoming boundary
(BHPW (2.20), l.621–627). -/
theorem isClosedEmbedding_placedCap (p : DiskPlacement) :
    IsClosedEmbedding (fun x : Source => placedCapEmbedding p x) := by
  exact ((placedCapEmbedding p).isEmbedding.continuous.comp continuous_subtypeVal).isClosedEmbedding
    ((placedCapEmbedding p).isEmbedding.injective.comp Subtype.val_injective)

/-- The placed cup retains exactly the original side condition on the
placed annulus (BHPW l.597–620). -/
theorem placedCup_inter_side (p : DiskPlacement) :
    p.place cup ∩ p.place (radialBand (1 / 8) ×ˢ univ) = ∅ := by
  simpa only [range_eq_empty, image_empty, DiskPlacement.cylinder, empty_prod] using
    hasRadialSide_cup.place circleTangle p

/-- The placed cap retains the same empty side boundary in the placed
annulus (BHPW (2.20), l.621–627). -/
theorem placedCap_inter_side (p : DiskPlacement) :
    p.place cap ∩ p.place (radialBand (1 / 8) ×ˢ univ) = ∅ := by
  simpa only [range_eq_empty, image_empty, DiskPlacement.cylinder, empty_prod] using
    hasRadialSide_cap.place circleTangle p

/-- The cap has no spatial points outside the disk (BHPW l.597–627). -/
theorem cap_spatial {z : DiskPlane × ℝ} (hz : z ∈ cap) : z.1 ∈ webDisk := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact (cup_subset hx).1

/-- Disjoint input disks keep a cup and a cap disjoint at every height
(BHPW l.597–627). -/
theorem disjoint_placedCup_cap {p q : DiskPlacement}
    (h : Disjoint (p '' webDisk) (q '' webDisk)) : Disjoint (p.place cup) (q.place cap) :=
  DiskPlacement.disjoint_placed h (fun _ hx => (cup_subset hx).1) (fun _ hx => cap_spatial hx)

/-- Disjoint input disks also keep both entire caps disjoint
(BHPW l.597–627). -/
theorem disjoint_placedCaps {p q : DiskPlacement}
    (h : Disjoint (p '' webDisk) (q '' webDisk)) : Disjoint (p.place cap) (q.place cap) :=
  DiskPlacement.disjoint_placed h (fun _ hx => cap_spatial hx) (fun _ hx => cap_spatial hx)

end ExoticS4.Movie.FoamCupModel
