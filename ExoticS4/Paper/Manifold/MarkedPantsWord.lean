import ExoticS4.Paper.Manifold.CompactPantsGroup
import ExoticS4.Paper.Manifold.MarkedAnnulusAttachment
import ExoticS4.Paper.Manifold.BarSelfTransport
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Anharmonic

/-!
# The positively oriented outer cuff of the satellite pants

At the actual attaching point 2 of X (2.6), l.861–866, inversion identifies the
reversed outer cuff with the positive peripheral loop at 0 based at 1/2.
We use the paper's path order and change the free basis to read the attaching word.
-/

open TauCeti ThricePuncturedSphere
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open StandardMarking

/-- The attaching loop at the common meridional basepoint of X (2.6). -/
def outerCuffLoop : Path (outerCuff 1) (outerCuff 1) := Circle.expLoop.map outerCuff.continuous

private theorem inversion_base : mob0Inf (compactPantsHomotopyEquiv (outerCuff 1)) = basePt := by
  apply Subtype.ext
  erw [coe_mob0Inf, coe_basePt]
  change 1 / (2 * ((1 : Circle) : ℂ)) = _
  simp

private def inversionGroup :=
  FundamentalGroup.homeomorphMulEquivOfEq mob0Inf inversion_base

private theorem inversion_outer :
    inversionGroup (compactPantsFundamentalGroup _ (pathGroupEquiv (pathClass outerCuffLoop))) =
      periph0 := by
  rw [pathGroupEquiv_pathClass]
  change FundamentalGroup.homeomorphMulEquivOfEq _ _ (FundamentalGroup.map _ _
    (FundamentalGroup.fromPath (.mk outerCuffLoop.symm))) = _
  erw [TauCeti.FundamentalGroup.map_fromPath, FundamentalGroup.homeomorphMulEquivOfEq_apply]
  erw [FundamentalGroup.mapOfEq_apply]
  dsimp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow, periph0]
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  congr 2
  ext t
  change (mob0Inf (compactPantsHomotopyEquiv
    (outerCuff (Circle.expLoop.symm t))) : ℂ) = (γ0 t : ℂ)
  erw [coe_mob0Inf, coe_γ0_eq_exp, expLoop_reverse]
  change 1 / (2 * (((Circle.expLoop t)⁻¹ : Circle) : ℂ)) = _
  rw [Circle.coe_inv, Circle.expLoop_apply, Circle.coe_exp]
  push_cast
  rw [show (2 * (Real.pi : ℂ) * (t : ℝ) * Complex.I) =
    2 * (Real.pi : ℂ) * Complex.I * (t : ℝ) by ring]
  field_simp

private def changeBasis : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![FreeGroup.of 0 * FreeGroup.of 1, (FreeGroup.of 0)⁻¹]

private def inverseBasis : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![(FreeGroup.of 1)⁻¹, FreeGroup.of 1 * FreeGroup.of 0]

private def cuffBasis : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
  MonoidHom.toMulEquiv changeBasis inverseBasis
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp [changeBasis, inverseBasis])
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp [changeBasis, inverseBasis])

/-- Invert the planar coordinate and compare based groups at the point 1/2
(X 864–867). Path-order classes map to reversed loops. -/
def invertedPantsGroup : PathGroup Pants (outerCuff 1) ≃* FundamentalGroup _ basePt :=
  pathGroupEquiv.trans <| (compactPantsFundamentalGroup _).trans inversionGroup

/-- Pointwise comparison with a based loop in the inverted plane, with the
path-order reversal made explicit (X 864–869). -/
theorem invertedPantsGroup_pathClass (α : Path (outerCuff 1) (outerCuff 1))
    (β : Path basePt basePt)
    (h : ∀ t, mob0Inf (compactPantsHomotopyEquiv (α t)) = β t) :
    invertedPantsGroup (pathClass α) = (FundamentalGroup.fromPath (.mk β))⁻¹ :=
  have he : invertedPantsGroup (pathClass α.symm) = FundamentalGroup.fromPath (.mk β) := by
    change inversionGroup (compactPantsFundamentalGroup _ (pathGroupEquiv (pathClass α.symm))) = _
    rw [pathGroupEquiv_pathClass, Path.symm_symm]
    change FundamentalGroup.homeomorphMulEquivOfEq _ _ (FundamentalGroup.map _ _
      (FundamentalGroup.fromPath (.mk α))) = _
    erw [TauCeti.FundamentalGroup.map_fromPath, FundamentalGroup.homeomorphMulEquivOfEq_apply]
    erw [FundamentalGroup.mapOfEq_apply]
    dsimp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow]
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    congr 2
    exact Path.ext (funext fun t ↦ h t)
  by simpa only [pathClass_symm, map_inv, inv_inv] using congrArg Inv.inv he

/-- The compact pants presentation in path order at its outer attaching point (X l.861–866). -/
def pantsPresentation : PathGroup Pants (outerCuff 1) ≃* FreeGroup (Fin 2) :=
  invertedPantsGroup.trans (fundamentalGroupMulEquivFreeGroup.trans cuffBasis)

/-- The positive attaching circle reads the word ab in the displayed basis (X (2.6)). -/
theorem pantsPresentation_outerCuff :
    pantsPresentation (pathClass outerCuffLoop) = FreeGroup.of 0 * FreeGroup.of 1 := by
  change changeBasis (fundamentalGroupMulEquivFreeGroup
    (inversionGroup (compactPantsFundamentalGroup _
      (pathGroupEquiv (pathClass outerCuffLoop))))) = _
  rw [inversion_outer, fundamentalGroupMulEquivFreeGroup_periph0]
  simp [changeBasis]

/-- Positive meridian of the hole at 1. Inversion fixes this puncture and path order
reverses its image in the library fundamental group (X l.861–864). -/
def innerMeridianOne : PathGroup Pants (outerCuff 1) :=
  invertedPantsGroup.symm periph1⁻¹

/-- Positive meridian of the hole at 0. Inversion carries 0 to infinity; the library's
positive peripheral there has affine clockwise orientation (X l.861–864). -/
def innerMeridianZero : PathGroup Pants (outerCuff 1) :=
  invertedPantsGroup.symm periphInf⁻¹

/-- These specific peripheral classes map to the two free generators. -/
theorem pantsPresentation_innerMeridians :
    pantsPresentation innerMeridianOne = FreeGroup.of 0 ∧
    pantsPresentation innerMeridianZero = FreeGroup.of 1 := by
  simp [pantsPresentation, innerMeridianOne, innerMeridianZero, cuffBasis, changeBasis]

/-- The actual attaching class is the path-ordered product of the two based meridians. -/
theorem outerCuff_eq_innerMeridians :
    pathClass outerCuffLoop = innerMeridianOne * innerMeridianZero := by
  apply pantsPresentation.injective
  rw [pantsPresentation_outerCuff, map_mul, pantsPresentation_innerMeridians.1,
    pantsPresentation_innerMeridians.2]

variable (p : ℕ) (hp : Odd p)

/-- The inclusion of the midheight compact pants in the glued bar (X l.861–866). -/
def fromMiddlePants : C(Pants, Bar p hp) :=
  (fromPants p hp).hom.comp
    ⟨fun z ↦ (z, (⟨1 / 2, by constructor <;> norm_num⟩ : I)), continuous_id.prodMk continuous_const⟩

/-- The meridian on the satellite side of the actual glued bar. -/
def barMeridian : C(Circle, Bar p hp) :=
  (fromExterior p hp).hom.comp <| (knotBoundary p hp).comp
    ⟨fun z ↦ (z, 1), continuous_id.prodMk continuous_const⟩

/-- Both inner meridians, included at the middle of the pants, multiply to the
satellite-side meridian based at the point identified by the gluing (X (2.6)). -/
theorem innerMeridians_eq_barMeridian :
    PathGroup.map (fromMiddlePants p hp) _ innerMeridianOne *
      PathGroup.map (fromMiddlePants p hp) _ innerMeridianZero =
        pathClass ((Circle.expLoop.map (barMeridian p hp).continuous).cast
          (outerCuff_eq_meridian p hp 1) (outerCuff_eq_meridian p hp 1)) := by
  rw [← map_mul, ← outerCuff_eq_innerMeridians, PathGroup.map_pathClass]
  exact congrArg pathClass (Path.ext (funext fun t ↦ outerCuff_eq_meridian p hp (Circle.expLoop t)))

end ExoticS4.KnotBar.Satellite.MarkedSatellite
