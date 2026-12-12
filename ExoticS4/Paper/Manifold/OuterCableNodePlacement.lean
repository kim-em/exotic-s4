import ExoticS4.Paper.Manifold.OuterCableNodeOverlap
import ExoticS4.Paper.Manifold.OuterCableCapSector

/-!
# The 5|7 node and the cap sector in the four-bar space

The core and cylinder inclusions agree in the tapered positive collar.
This identifies the inverse of the actual node chart with the inverse of
the cap sector there (X l.597–605, 619–623, 692–711).
-/

set_option autoImplicit false

noncomputable section

namespace ExoticS4.KnotBar.FourBarAttachment

open CableBar ProductBar

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)
local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "chart" => outerCableSectorChart H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- On the positive overlap of the tapered sector, the C-node inverse and
the polygon-0 cable sector inverse give the same four-bar point. -/
theorem outerCableNode_sector_agreement (p : outerSectorWindow)
    (hp : 1 / 2 < (outerSectorHeight p : ℝ)) :
    let h : Band := ⟨outerSectorHeight p, hp, (outerSectorHeight p).property.2⟩
    j (slotFiveSevenChart.symm (outerCableNodeParam p.val.1 h)) =
      (chart).symm (outerSectorCapParam p.val) := by
  let h : Band := ⟨outerSectorHeight p, hp, (outerSectorHeight p).property.2⟩
  let T := threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let B := CableHandleAttachment.cableMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ taperedEndCollars
  dsimp only
  rw [(outerCableNode_overlap p.val.1 h).2, outerCableSectorChart_symm_param]
  have hi := DFunLike.congr_fun (CableHandleAttachment.cableMap_comp_core H₁₂ roundedProductBarPiece
    a₁₂ b₁₂ a₄₅ b₄₅ taperedEndCollars) (taperedRightCollar (p.val.1.val, h))
  calc
    _ = T (B (CableBar.coreMap taperedEndCollars (taperedRightCollar (p.val.1.val, h)))) := congrArg T hi.symm
    _ = T (B (CableBar.cylinderMap taperedEndCollars (rightEnd (p.val.1.val, h)))) :=
      congrArg (fun y ↦ T (B y)) (core_right_eq_cylinder taperedEndCollars (p.val.1.val, h))
    _ = _ := by
      apply congrArg T
      simp only [B, CableHandleAttachment.cableMap, CableBar.cylinderMap, ContinuousMap.coe_mk,
        OpenGlue.lift_inr]
      exact congrArg _ (Prod.ext rfl (Subtype.ext rfl))

/-- At that common point the C-node fibre and base phases are the indicated
monomials in the two torus coordinates of the cap sector. -/
theorem outerCableNode_sector_torus (p : outerSectorWindow)
    (hp : 1 / 2 < (outerSectorHeight p : ℝ)) :
    let h : Band := ⟨outerSectorHeight p, hp, (outerSectorHeight p).property.2⟩
    let y := taperedRightCollar (p.val.1.val, h)
    let z := outerSectorCapParam p.val
    (PantsShear.phase ((slotFiveSevenChart y).1 - 2),
      PantsShear.phase ((slotFiveSevenChart y).2 - 1)) = ((z.1.2 : ℂ) / (z.1.1 : ℂ), (z.1.1 : ℂ)⁻¹) :=
  outerCableNode_torus p.val.1 _

end ExoticS4.KnotBar.FourBarAttachment
