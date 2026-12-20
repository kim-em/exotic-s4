/-
Based self circles in the whole-core collar of the rounded product bar.
-/
module

public import ExoticS4.Paper.Manifold.ProductBarSelf

public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
import TauCeti.Geometry.Manifold.Orientation.Euclidean.Basic
import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Geometry.Manifold.Orientation.Prod
import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Orientation
import TauCeti.Topology.Homotopy.Path

/-!
# Self-circle words through the whole rounded-core collar

The two self cuffs at depth one half in the actual whole-core collar have the
same based loop classes as the two middle-slice generators, using the tracks
of the basepoints for transport (X l.626–632, l.720–721).
-/

public section

open Set Topology
open scoped unitInterval Manifold ContDiff
open TauCeti.EuclideanHalfSpace

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

private instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

private def roundedAmbientOrientation : TauCeti.Manifold.Orientation ambientModel Ambient (Fin 3) :=
  (Complex.orientation.sphereOrientation.prod Complex.orientation.sphereOrientation).prod
    TauCeti.Manifold.Orientation.real

/-- The rounded product core has the restriction of the product orientation of the two
circle coordinates and the real height (X l.645–656). -/
def roundedCoreOrientation :
    TauCeti.Manifold.Orientation (𝓡∂ 3) roundedCore (Fin 3) :=
  roundedAmbientOrientation.scalarRegularSublevel (coreEquation_contMDiff.of_le (by simp))
    coreEquation_regular ambient_dim

/-- The rounded boundary has its outward-normal orientation (X l.645–656). -/
def roundedBoundaryOrientation : TauCeti.Manifold.Orientation (𝓡 2) RoundedBoundary (Fin 2) :=
  TauCeti.boundaryOrientation roundedCoreOrientation

/-- The open rounded interior has the inherited ambient orientation (X l.645–656). -/
def roundedInteriorOrientation :
    TauCeti.Manifold.Orientation ambientModel roundedInterior (Fin 3) :=
  roundedAmbientOrientation.restrict roundedInterior

private def coreDepth (t : I) : normalIioOpens 1 :=
  (homeomorphNormalIioOpens 1).symm
    ⟨(t : ℝ) / 2, div_nonneg t.property.1 (by norm_num),
      lt_of_le_of_lt (div_le_div_of_nonneg_right t.property.2 (by norm_num)) (by norm_num)⟩

private theorem coreDepth_continuous : Continuous coreDepth :=
  (homeomorphNormalIioOpens 1).symm.continuous.comp
    (((continuous_subtypeVal (p := fun t : ℝ ↦ t ∈ I)).div_const (2 : ℝ)).subtype_mk _)

private theorem coreDepth_zero : coreDepth 0 = normalIioOpensZero one_pos := by
  unfold coreDepth
  apply (homeomorphNormalIioOpens 1).injective
  rw [Homeomorph.apply_symm_apply, homeomorphNormalIioOpens_normalIioOpensZero]
  apply Subtype.ext
  simp

private theorem coreDepth_ne_zero {t : I} (ht : t ≠ 0) : (coreDepth t).val.val 0 ≠ 0 := by
  have hn : (t : ℝ) ≠ 0 := fun h ↦ ht (Subtype.ext h)
  intro h
  apply hn
  have he := (coe_homeomorphNormalIioOpens (coreDepth t)).trans h
  change ((homeomorphNormalIioOpens 1)
    ((homeomorphNormalIioOpens 1).symm ⟨(t : ℝ) / 2, _⟩)).val = 0 at he
  rw [Homeomorph.apply_symm_apply] at he
  linarith

private def fromSelfCuff (horizontal : Bool) (p : I × I) : roundedCore :=
  roundedCoreCollar (selfCuff horizontal (Circle.expLoop p.2), coreDepth p.1)

private theorem fromSelfCuff_continuous (horizontal : Bool) :
    Continuous (fromSelfCuff horizontal) :=
  roundedCoreCollar.continuous.comp
    (((selfCuff horizontal).continuous.comp (Circle.expLoop.continuous.comp continuous_snd)).prodMk
      (coreDepth_continuous.comp continuous_fst))

private theorem fromSelfCuff_interior (horizontal : Bool) (p : I × I) (hp : p.1 ≠ 0) :
    (fromSelfCuff horizontal p).val ∈ roundedInterior := by
  have h := (roundedCoreCollar.apply_mem_interior_iff
    (selfCuff horizontal (Circle.expLoop p.2), coreDepth p.1)).2 (coreDepth_ne_zero hp)
  rw [roundedCore_interior] at h
  exact h

private theorem fromSelfCuff_zero (horizontal : Bool) (t : I) :
    fromSelfCuff horizontal (0, t) = (selfCuff horizontal (Circle.expLoop t)).val := by
  rw [fromSelfCuff]
  simp [coreDepth_zero]

private def torusTrack (horizontal : Bool) (p : I × I) : cutTorus :=
  ⟨(fromSelfCuff horizontal p).val.1, by
    change 1 / 2 < torusRadiusSq (fromSelfCuff horizontal p).val.1
    by_cases hp : p.1 = 0
    · obtain ⟨r, t⟩ := p
      change r = 0 at hp
      subst r
      rw [fromSelfCuff_zero]
      have h := (abs_le.mp (Complex.abs_re_le_norm (Circle.expLoop t : ℂ))).1
      rw [Circle.norm_coe] at h
      cases horizontal
      · rw [selfCuff_vertical_torus]
        simp only [torusRadiusSq, Circle.coe_one, Complex.one_re]
        linarith
      · rw [selfCuff_horizontal_torus]
        simp only [torusRadiusSq, Circle.coe_one, Complex.one_re]
        linarith
    · have h := fromSelfCuff_interior horizontal p hp
      change (fromSelfCuff horizontal p).val.2 ^ 2 + 1 / 2 -
        torusRadiusSq (fromSelfCuff horizontal p).val.1 < 0 at h
      linarith [sq_nonneg (fromSelfCuff horizontal p).val.2]⟩

private theorem torusTrack_continuous (horizontal : Bool) : Continuous (torusTrack horizontal) :=
  (continuous_fst.comp (continuous_subtypeVal.comp
    (fromSelfCuff_continuous horizontal))).subtype_mk _

/-- Run the actual self circle through the whole rounded-core collar to depth one half. -/
def selfCuffAtDepth (horizontal : Bool) (t : I) : roundedInterior :=
  ⟨(fromSelfCuff horizontal (1, t)).val,
    fromSelfCuff_interior horizontal (1, t) one_ne_zero⟩

private theorem selfCuffAtDepth_continuous (horizontal : Bool) :
    Continuous (selfCuffAtDepth horizontal) :=
  let h := (fromSelfCuff_continuous horizontal).comp
    (continuous_const.prodMk (continuous_id : Continuous (id : I → I)))
  (continuous_subtypeVal.comp h).subtype_mk _

private theorem fromSelfCuff_endpoints (horizontal : Bool) (r : I) :
    fromSelfCuff horizontal (r, 0) = fromSelfCuff horizontal (r, 1) := by
  unfold fromSelfCuff
  have he : Circle.expLoop 0 = Circle.expLoop 1 :=
    Circle.expLoop.source.trans Circle.expLoop.target.symm
  rw [he]

/-- The based loop at depth one half in the whole rounded-core collar. -/
def selfCuffDepthLoop (horizontal : Bool) :
    Path (selfCuffAtDepth horizontal 0) (selfCuffAtDepth horizontal 0) where
  toFun := selfCuffAtDepth horizontal
  continuous_toFun := selfCuffAtDepth_continuous horizontal
  source' := rfl
  target' := Subtype.ext <|
    congrArg (fun q : roundedCore ↦ q.val) (fromSelfCuff_endpoints horizontal 1).symm

/-- The middle loop read in the product torus chart, with its preferred basepoint. -/
def selfMiddleLoop (horizontal : Bool) : Path roundedBase roundedBase :=
  roundedSliceLoop (if horizontal then horizontalLoop else verticalLoop)

private def selfTrack (horizontal : Bool) (p : I × I) : roundedInterior :=
  roundedInteriorHomeomorph.symm (torusTrack horizontal p,
    (p.1 : ℝ) * (roundedInteriorHomeomorph (selfCuffAtDepth horizontal p.2)).2)

private theorem selfTrack_continuous (horizontal : Bool) : Continuous (selfTrack horizontal) :=
  roundedInteriorHomeomorph.symm.continuous.comp ((torusTrack_continuous horizontal).prodMk
    ((continuous_subtypeVal.comp continuous_fst).mul (continuous_snd.comp
      (roundedInteriorHomeomorph.continuous.comp
        ((selfCuffAtDepth_continuous horizontal).comp continuous_snd)))))

private theorem selfTrack_zero (horizontal : Bool) (t : I) :
    selfTrack horizontal (0, t) = selfMiddleLoop horizontal t := by
  apply roundedInteriorHomeomorph.injective
  unfold selfTrack selfMiddleLoop
  rw [Homeomorph.apply_symm_apply, roundedSliceLoop_coords]
  refine Prod.ext (Subtype.ext ?_) (zero_mul _)
  change (fromSelfCuff horizontal (0, t)).val.1 = _
  rw [fromSelfCuff_zero]
  cases horizontal
  · simp only [Bool.false_eq_true, ite_false, selfCuff_vertical_torus,
      cutTorusHomeomorph_vertical, verticalLoop_val]
  · simp only [ite_true, selfCuff_horizontal_torus,
      cutTorusHomeomorph_horizontal, horizontalLoop_val]

private theorem selfTrack_one (horizontal : Bool) (t : I) :
    selfTrack horizontal (1, t) = selfCuffAtDepth horizontal t := by
  apply roundedInteriorHomeomorph.injective
  unfold selfTrack
  rw [Homeomorph.apply_symm_apply]
  refine Prod.ext (Subtype.ext ?_) (one_mul _)
  rw [roundedInteriorHomeomorph_proj]
  rfl

private theorem selfTrack_endpoints (horizontal : Bool) (r : I) :
    selfTrack horizontal (r, 0) = selfTrack horizontal (r, 1) := by
  have he : selfCuffAtDepth horizontal 0 = selfCuffAtDepth horizontal 1 :=
    Subtype.ext (congrArg (fun q : roundedCore ↦ q.val) (fromSelfCuff_endpoints horizontal 1))
  unfold selfTrack
  rw [he]
  exact congrArg (fun q ↦ roundedInteriorHomeomorph.symm
    (q, (r : ℝ) * (roundedInteriorHomeomorph (selfCuffAtDepth horizontal 1)).2))
    (Subtype.ext (congrArg (fun x : roundedCore ↦ x.val.1) (fromSelfCuff_endpoints horizontal r)))

/-- The self loop measured by the actual whole-core collar is related to the middle
generator by transport along the path of basepoints (X l.626–632 and l.720–721). -/
theorem selfCuffDepthLoop_based (horizontal : Bool) :
    ∃ p : Path roundedBase (selfCuffAtDepth horizontal 0),
      ((selfMiddleLoop horizontal).trans p).Homotopic (p.trans (selfCuffDepthLoop horizontal)) := by
  refine Path.exists_trans_homotopic_trans_of_homotopicWith ⟨?_⟩
  exact { toFun := selfTrack horizontal
          continuous_toFun := selfTrack_continuous horizontal
          map_zero_left := selfTrack_zero horizontal
          map_one_left := selfTrack_one horizontal
          prop' := selfTrack_endpoints horizontal }

/-- With the basing tail provided by the collar homotopy, the two actual self circles
give the two specified free generators (X l.720–721). -/
theorem roundedGroupEquiv_selfCuffDepth (horizontal : Bool) :
    ∃ p : Path roundedBase (selfCuffAtDepth horizontal 0),
      roundedGroupEquiv (pathClass ((p.trans (selfCuffDepthLoop horizontal)).trans p.symm)) =
        FreeGroup.of (if horizontal then (0 : Fin 2) else 1) := by
  obtain ⟨p, hp⟩ := selfCuffDepthLoop_based horizontal
  refine ⟨p, ?_⟩
  have hc : (((selfMiddleLoop horizontal).trans p).trans p.symm).Homotopic
      (selfMiddleLoop horizontal) := by
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  have hloop := (hp.hcomp (Path.Homotopic.refl p.symm)).symm.trans hc
  rw [pathClass_eq hloop]
  cases horizontal
  · exact roundedGroupEquiv_cuttingCircles.2
  · exact roundedGroupEquiv_cuttingCircles.1

end

end ExoticS4.KnotBar.ProductBar
