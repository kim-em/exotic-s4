module

public import ExoticS4.Lib.Movie.FoamCupModel
public import ExoticS4.Lib.Gl2.Blanchet.RadialProductCollar

/-!
# Reflection of the embedded cup and its product collars

Vertical reflection reverses the chronological markings and produces the
embedded cap from the explicit cup disk (BHPW (2.20), l.621–627).
All statements concern the actual subsets and smooth parametrizations.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.DiskPlacement

open Set Function Topology

/-- Vertical reflection exchanges every pair of height sections
(BHPW (2.20), l.621–627). -/
theorem sectionAt_reflect (S : Set (DiskPlane × ℝ)) (t : ℝ) :
    sectionAt (reflect '' S) t = sectionAt S (1 - t) := by
  ext x
  constructor
  · rintro ⟨z, hz, h⟩
    have hz' : (x, 1 - t) = z := Prod.ext (congrArg Prod.fst h).symm
      (by have ht := congrArg Prod.snd h; dsimp [reflect, changeHeight] at ht; linarith)
    change (x, 1 - t) ∈ S
    exact hz'.symm ▸ hz
  · intro hx
    exact ⟨(x, 1 - t), hx, by simp [reflect, changeHeight]⟩

/-- Reflection is involutive on the whole thickened plane
(BHPW (2.20), l.621–627). -/
theorem reflect_involutive : Involutive reflect := by
  intro z
  exact Prod.ext rfl (sub_sub_cancel 1 z.2)

/-- Reflection twice preserves every complete surface subset
(BHPW (2.20), l.621–627). -/
theorem reflect_image_reflect (S : Set (DiskPlane × ℝ)) :
    reflect '' (reflect '' S) = S := by
  exact (image_image reflect reflect S).trans ((congrArg (fun f => f '' S)
    (show (fun z => reflect (reflect z)) = id from funext reflect_involutive)).trans (image_id S))

/-- Reflection exchanges the specified incoming and outgoing product
collars with the same positive width (BHPW (2.20), l.621–627). -/
theorem HasProductEnds.reflect {S : Set (DiskPlane × ℝ)} {K L : Set DiskPlane}
    {ε : ℝ} (h : HasProductEnds S K L ε) :
    HasProductEnds (reflect '' S) L K ε := by
  exact ⟨h.1, fun t ht => (sectionAt_reflect S t).trans
    (h.2.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩),
    fun t ht => (sectionAt_reflect S t).trans
    (h.2.1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)⟩

end ExoticS4.Gl2.Blanchet.DiskPlacement

namespace ExoticS4.Movie.FoamCupModel

open ExoticS4.Gl2.Blanchet Set Function Topology
open scoped Manifold ContDiff

/-- The cap is the actual vertically reflected cup, with the circle
incoming and the empty web outgoing (BHPW (2.20), l.621–627). -/
def cap : Set (DiskPlane × ℝ) := DiskPlacement.reflect '' cup

/-- The reflected planar extension parametrizes the cap disk
(BHPW (2.20), l.621–627). -/
def capExtension (x : DiskPlane) : DiskPlane × ℝ :=
  DiskPlacement.reflect (parametrization x)

/-- Vertical reflection is smooth on the full thickened plane
(BHPW (2.20), l.621–627). -/
theorem contDiff_reflect : ContDiff ℝ ∞ DiskPlacement.reflect := by
  exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)

/-- The reflected extension has the reflected global smooth left inverse
(BHPW (2.20), l.621–627). -/
theorem isSmoothEmbedding_capExtension :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, DiskPlane)
      𝓘(ℝ, DiskPlane × ℝ) ∞ capExtension := by
  exact (contDiff_reflect.comp contDiff_parametrization).contMDiff.isSmoothEmbedding_of_leftInverse
    (by simp) ((contDiff_retract.comp contDiff_reflect).of_le (by simp)).contMDiff
    (fun x => (congrArg retract (DiskPlacement.reflect_involutive (parametrization x))).trans
      (leftInverse_retract x))

/-- The cap parametrization retains the same entire closed disk source
(BHPW (2.20), l.621–627). -/
def capParametrization (x : Source) : DiskPlane × ℝ := capExtension x

/-- The cap is an embedded disk including its incoming boundary
(BHPW (2.20), l.621–627). -/
theorem isClosedEmbedding_capParametrization : IsClosedEmbedding capParametrization := by
  exact (contDiff_reflect.comp contDiff_parametrization).continuous.comp continuous_subtypeVal
    |>.isClosedEmbedding
      (isSmoothEmbedding_capExtension.isEmbedding.injective.comp Subtype.val_injective)

/-- The disk parametrization covers precisely the entire cap
(BHPW (2.20), l.621–627). -/
theorem range_capParametrization : range capParametrization = cap := by
  exact (range_comp DiskPlacement.reflect diskParametrization)

/-- The cap has exact product collars with the incoming and outgoing
markings exchanged (BHPW (2.20), l.621–627). -/
theorem hasProductEnds_cap :
    DiskPlacement.HasProductEnds cap boundaryCircle ∅ (1 / 8) :=
  hasProductEnds_cup.reflect

/-- Reflecting the cap recovers the original entire cup
(BHPW (2.20), l.621–627). -/
theorem reflect_cap : DiskPlacement.reflect '' cap = cup :=
  DiskPlacement.reflect_image_reflect cup

/-- The cap is compact, including the incoming boundary circle
(BHPW (2.20), l.621–627). -/
theorem isCompact_cap : IsCompact cap :=
  isCompact_cup.image contDiff_reflect.continuous

/-- Reflection negates the differential of the height and creates no
additional critical point (BHPW (2.20), l.621–627). -/
theorem hasFDerivAt_cap_height (x : DiskPlane) :
    HasFDerivAt (fun y => (capExtension y).2) (-((3 / 2 : ℝ) • innerSL ℝ x)) x := by
  exact (hasFDerivAt_height x).const_sub 1

/-- The cap has exactly its central death as a critical point
(BHPW (2.20), l.621–627). -/
theorem cap_height_critical_iff (x : DiskPlane) :
    fderiv ℝ (fun y => (capExtension y).2) x = 0 ↔ x = 0 := by
  simpa only [(hasFDerivAt_cap_height x).fderiv, neg_eq_zero,
    ← (hasFDerivAt_height x).fderiv] using height_critical_iff x

end ExoticS4.Movie.FoamCupModel
