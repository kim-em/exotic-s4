import ExoticS4.Paper.Manifold.SatelliteSmoothCuffParam
import ExoticS4.Paper.Manifold.SatelliteBoundaryModelEquivalence

/-!
# Comparing the external parameters of the satellite boundary

The preferred smooth parametrization and the standard boundary homeomorphism
use the same rounded external cuff. The former is based at the low upper
corner. Its standard coordinate is the image of one under the perimeter phase
in this realization of the external circle of Paper X, §2.4, lines 867–878.
Lines 875–883 describe the commutator up to conjugation and reversal.
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
open CornerRounding CutPants DrilledTube StandardMarking BarAtlas

private theorem homotopicRel_precomp_singleton {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f g : C(Y, Z)} {a : X} {b : Y} (h : f.HomotopicRel g {b}) (e : C(X, Y)) (he : e a = b) :
    (f.comp e).HomotopicRel (g.comp e) {a} := by
  obtain ⟨F⟩ := h
  refine ⟨{ toFun := fun q ↦ F (q.1, e q.2)
            continuous_toFun := F.continuous.comp (continuous_fst.prodMk
              (e.continuous.comp continuous_snd))
            map_zero_left := fun x ↦ F.apply_zero (e x)
            map_one_left := fun x ↦ F.apply_one (e x)
            prop' := ?_ }⟩
  intro t x hx
  obtain rfl : x = a := hx
  exact F.prop t _ (mem_singleton_iff.mpr he)

namespace CornerRounding.PreferredSmoothCuff

variable {p : ℕ} {hp : Odd p} (D : PreferredSmoothCuff p hp)

/-- Change the positive perimeter parameter to the preferred smooth parameter
(Paper X, lines 873–883). -/
def perimeterToSmoothPhase : Circle ≃ₜ Circle :=
  (roundedCuffHomeomorph p hp longitudeWinding).trans D.param.symm

/-- Given a preferred smooth cuff, its change from the perimeter parameter fixes the marked
point (Paper X, lines 873–883). -/
@[simp] theorem perimeterToSmoothPhase_one : D.perimeterToSmoothPhase 1 = 1 := by
  change D.param.symm (roundedCuffHomeomorph p hp longitudeWinding 1) = _
  rw [← D.base, D.param.symm_apply_apply]

/-- Given a preferred smooth cuff, its angular change from the positive perimeter parameter is
homotopic to the identity relative to the marked point (Paper X, lines 873–883). -/
theorem perimeterToSmoothPhase_homotopicRel :
    D.perimeterToSmoothPhase.toContinuousMap.HomotopicRel (ContinuousMap.id Circle) {1} := by
  obtain ⟨F⟩ := D.homotopic
  refine ⟨(F.compContinuousMap D.param.symm.toContinuousMap).symm.cast rfl ?_⟩
  exact ContinuousMap.ext fun w ↦ D.param.symm_apply_apply w

/-- Given a preferred smooth cuff, its change from the positive perimeter to the smooth
parameter has degree one (Paper X, lines 873–883). -/
theorem perimeterToSmoothPhase_degree :
    D.perimeterToSmoothPhase.toContinuousMap.circleDegree = 1 :=
  D.perimeterToSmoothPhase_homotopicRel.homotopic.circleDegree_eq.trans
    ContinuousMap.circleDegree_id

/-- Given a preferred smooth cuff, the inverse parameter change is homotopic to the identity
relative to the marked point (Paper X, lines 873–883). -/
theorem perimeterToSmoothPhase_symm_homotopicRel :
    D.perimeterToSmoothPhase.symm.toContinuousMap.HomotopicRel (ContinuousMap.id Circle) {1} := by
  let m := roundedCuffHomeomorph p hp longitudeWinding
  obtain ⟨F⟩ := D.homotopic
  refine ⟨(F.compContinuousMap m.symm.toContinuousMap).cast rfl ?_⟩
  exact ContinuousMap.ext fun w ↦ m.symm_apply_apply w

/-- The exact change from the external parameter of the standard boundary
homeomorphism to the preferred smooth parameter (Paper X, lines 864–883). -/
def standardToSmoothPhase : Circle ≃ₜ Circle :=
  (modelCuffPhase p hp longitudeWinding 2).trans D.perimeterToSmoothPhase

/-- Given a preferred smooth cuff, the standard angle of the marked corner corresponds to smooth
parameter one (Paper X, lines 873–883). -/
theorem standardToSmoothPhase_marked :
    D.standardToSmoothPhase (perimeterPhase p hp longitudeWinding 1) = 1 := by
  change D.perimeterToSmoothPhase
    (modelCuffPhase p hp longitudeWinding 2 (perimeterPhase p hp longitudeWinding 1)) = 1
  simp [modelCuffPhase]

/-- Given a preferred smooth cuff, its phase change agrees up to based homotopy with the native
perimeter phase of the original standard homeomorphism. (Paper X, §2.2, lines 652–656 and §2.4,
lines 864–883). -/
theorem standardToSmoothPhase_homotopicRel :
    D.standardToSmoothPhase.toContinuousMap.HomotopicRel
      (modelCuffPhase p hp longitudeWinding 2).toContinuousMap
      {perimeterPhase p hp longitudeWinding 1} := by
  let m := modelCuffPhase p hp longitudeWinding 2
  obtain ⟨F⟩ := homotopicRel_precomp_singleton D.perimeterToSmoothPhase_homotopicRel
    m.toContinuousMap (a := perimeterPhase p hp longitudeWinding 1) (by simp [m, modelCuffPhase])
  exact ⟨F.cast rfl (ContinuousMap.id_comp _)⟩

/-- Precompose the standard external cuff by this parameter to obtain the
inverse smooth perimeter chosen for the low satellite boundary marking.
Paper X, §2.4, lines 875–883, allows reversal of the external circle. -/
def reversedStandardPhase : Circle ≃ₜ Circle :=
  (Homeomorph.inv Circle).trans D.standardToSmoothPhase.symm

/-- Given a preferred smooth cuff, its reversed parameter change sends one to the standard angle
of the low upper corner (Paper X, lines 873–883). -/
theorem reversedStandardPhase_one :
    D.reversedStandardPhase 1 = perimeterPhase p hp longitudeWinding 1 := by
  change D.standardToSmoothPhase.symm ((1 : Circle)⁻¹) = _
  rw [inv_one]
  exact (congrArg D.standardToSmoothPhase.symm D.standardToSmoothPhase_marked.symm).trans
    (D.standardToSmoothPhase.symm_apply_apply _)

/-- Given a preferred smooth cuff, the reversed parameter change is homotopic relative to the
marked input point to the native perimeter phase applied to the inverse circle coordinate (Paper
X, lines 876–883). -/
theorem reversedStandardPhase_homotopicRel :
    D.reversedStandardPhase.toContinuousMap.HomotopicRel
      ((Homeomorph.inv Circle).trans (perimeterPhase p hp longitudeWinding)).toContinuousMap
      {1} := by
  let m := perimeterPhase p hp longitudeWinding
  let r := Homeomorph.inv Circle
  obtain ⟨F⟩ := homotopicRel_precomp_singleton D.perimeterToSmoothPhase_symm_homotopicRel
    r.toContinuousMap (a := 1) inv_one
  refine ⟨(F.compContinuousMap m.toContinuousMap).cast ?_ ?_⟩
  · apply ContinuousMap.ext
    intro w
    change m (D.perimeterToSmoothPhase.symm (w⁻¹)) = _
    simp [reversedStandardPhase, standardToSmoothPhase, modelCuffPhase, m]
  · rfl

/-- Given a preferred smooth cuff, its reversed parameter change has degree opposite to the
degree of the perimeter phase (Paper X, lines 876–883). -/
theorem reversedStandardPhase_degree :
    D.reversedStandardPhase.toContinuousMap.circleDegree =
      -(perimeterPhase p hp longitudeWinding).toContinuousMap.circleDegree := by
  refine D.reversedStandardPhase_homotopicRel.homotopic.circleDegree_eq.trans ?_
  change ((perimeterPhase p hp longitudeWinding).toContinuousMap.comp
    (Homeomorph.inv Circle).toContinuousMap).circleDegree = _
  simp [ContinuousMap.circleDegree_comp, ContinuousMap.circleDegree_inv]

variable (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
  (hH : ∀ w, physicalBar p hp (H (markedCuff 2 w)).val =
    (threeCuffs p hp longitudeWinding 1 2 (modelCuffPhase p hp longitudeWinding 2 w)).val)

include hH in
/-- Given a boundary homeomorphism with the standard external cuff formula,
its restriction to that cuff is the preferred smooth parametrization composed
with the change of circle parameter. The external circle is the one in Paper X,
§2.4, lines 867–878. -/
theorem standardToSmoothPhase_apply (w : Circle) :
    H (markedCuff 2 w) = D.toContinuousMap (D.standardToSmoothPhase w) := by
  apply Subtype.ext
  apply (physicalBar p hp).injective
  rw [hH]
  let m := roundedCuffHomeomorph p hp longitudeWinding
  let u := modelCuffPhase p hp longitudeWinding 2 w
  have he : D.param (D.standardToSmoothPhase w) = m u := by
    change D.param (D.param.symm (m u)) = m u
    exact D.param.apply_symm_apply _
  change (threeCuffs p hp longitudeWinding 1 2 u).val =
    physicalBar p hp (D.param (D.standardToSmoothPhase w)).val.val
  rw [he, roundedCuffHomeomorph_physical]
  rfl

include hH in
set_option maxRecDepth 4096 in
/-- Given a preferred smooth cuff and a boundary homeomorphism with the standard external cuff
formula, the reversed parameter change gives the inverse smooth traversal chosen for the based
boundary marking (Paper X, §2.4, lines 875–883). -/
theorem reversedStandardPhase_apply (w : Circle) :
    H (markedCuff 2 (D.reversedStandardPhase w)) = D.toContinuousMap w⁻¹ :=
  (D.standardToSmoothPhase_apply H hH _).trans
    (congrArg D.toContinuousMap (D.standardToSmoothPhase.apply_symm_apply w⁻¹))

end CornerRounding.PreferredSmoothCuff
end ExoticS4.KnotBar.Satellite.MarkedSatellite
