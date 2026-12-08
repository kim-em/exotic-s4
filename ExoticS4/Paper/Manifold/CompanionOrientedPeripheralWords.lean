import ExoticS4.Paper.Manifold.CompanionLongitudeComparison
import ExoticS4.Paper.Manifold.CompanionPolynomialMeridian
import ExoticS4.Paper.Manifold.CompanionPolynomialWinding

/-!
# The oriented words of the selected companion torus

The defining polynomial winds positively on the geometric transverse
contour and on the positive selected meridian. This selects the positive
Bézout word in the same basing that already identifies the preferred
longitude.
-/

open TauCeti Set Topology FundamentalGroup Multiplicative
open scoped unitInterval Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite.CompanionGeometricPresentation

open CompanionPolynomial

private abbrev classOf {X : Type*} [TopologicalSpace X] {x : X} (q : Path x x) :
    FundamentalGroup X x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)

private def wordWinding (p : ℕ) (hp : Odd p) : TorusKnotGroup p →* Multiplicative ℤ :=
  (winding p hp (base p hp)).comp (groupEquiv p hp).symm.toMonoidHom

private theorem wordWinding_companionMeridian (p : ℕ) (hp : Odd p) :
    wordWinding p hp (companionMeridian p) = ofAdd (1 : ℤ) := by
  let R : ℝ := cliffordRadius
  have hR : 0 < R ∧ R < 1 := cliffordRadius.property
  let lo : Ioo (0 : ℝ) 1 := ⟨R / 2, by constructor <;> linarith [hR.1, hR.2]⟩
  let hi : Ioo (0 : ℝ) 1 := ⟨(R + 1) / 2, by constructor <;> linarith [hR.1, hR.2]⟩
  have hlo : lo.val < R := by dsimp [lo]; linarith [hR.1]
  have hhi : R < hi.val := by dsimp [hi]; linarith [hR.2]
  rw [← groupEquiv_transverseContour p hp lo hi hlo hhi]
  change winding p hp (base p hp) ((groupEquiv p hp).symm
    (groupEquiv p hp (classOf (transverseContour p hp lo hi hlo hhi)))) = _
  rw [MulEquiv.symm_apply_apply, winding_fromPath, degree_direction_transverseContour]

private theorem transport_back_loop {X : Type*} [TopologicalSpace X] {x y : X}
    (a : Path x y) (q : Path y y) :
    (fundamentalGroupMulEquivOfPath a).symm (classOf q) = classOf (KnotBar.basedLoop a q) := by
  rw [fundamentalGroupMulEquivOfPath_symm_apply]
  change FundamentalGroup.fromPath (_ : Path.Homotopic.Quotient x x) = _
  simp only [classOf, KnotBar.basedLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

private theorem winding_basing (p : ℕ) (hp : Odd p) {x y : CompanionComplement p hp}
    (a : Path x y) (q : Path y y) :
    winding p hp x ((fundamentalGroupMulEquivOfPath a).symm (classOf q)) =
      winding p hp y (classOf q) := by
  rw [transport_back_loop, winding_fromPath, winding_fromPath, KnotBar.basedLoop,
    Path.map_trans, Path.map_trans, ← Path.map_symm]
  apply congrArg ofAdd
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity)
  rw [← Circle.angleChange_eq_degree_mul, ← Circle.angleChange_eq_degree_mul,
    Circle.angleChange_trans, Circle.angleChange_trans, Circle.angleChange_symm]
  ring

private theorem wordWinding_selectedMeridian (p : ℕ) (hp : Odd p)
    (a : Path (base p hp) (CompanionTubeLocal.includeLocal p hp (CompanionTubeLocal.localBase p hp))) :
    wordWinding p hp (groupEquiv p hp
      ((fundamentalGroupMulEquivOfPath a).symm (selectedMeridianClass p hp))) = ofAdd (1 : ℤ) := by
  change winding p hp (base p hp) ((groupEquiv p hp).symm (groupEquiv p hp
    ((fundamentalGroupMulEquivOfPath a).symm (selectedMeridianClass p hp)))) = _
  rw [MulEquiv.symm_apply_apply, selectedMeridianClass, FundamentalGroup.map_fromPath, winding_basing,
    winding_fromPath, degree_direction_localMeridian]

/-- A common physical basing identifies both original selected oriented peripheral loops. -/
theorem exists_selectedOrientedPeripheral_words (p : ℕ) (hp : Odd p) :
    ∃ a : Path (base p hp) (CompanionTubeLocal.includeLocal p hp (CompanionTubeLocal.localBase p hp)),
      let read := (fundamentalGroupMulEquivOfPath a).symm.trans (groupEquiv p hp)
      read (selectedMeridianClass p hp) = companionMeridian p ∧
        read (selectedLongitudeClass p hp) = companionLongitude p := by
  obtain ⟨a, hm, hl⟩ := exists_selectedPeripheral_words p hp
  refine ⟨a, hm.resolve_right ?_, hl⟩
  intro hinv
  have h := wordWinding_selectedMeridian p hp a
  change groupEquiv p hp ((fundamentalGroupMulEquivOfPath a).symm (selectedMeridianClass p hp)) =
    (companionMeridian p)⁻¹ at hinv
  rw [hinv, map_inv, wordWinding_companionMeridian] at h
  have he := congrArg (fun z : Multiplicative ℤ ↦ z.toAdd) h
  norm_num [toAdd_inv] at he

end ExoticS4.KnotBar.Satellite.CompanionGeometricPresentation
