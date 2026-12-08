import ExoticS4.Paper.Manifold.FourBarVertexCollapse
import ExoticS4.Paper.Manifold.StripTwoPrintedAttachment

/-!
# Core and final-bar collapse for the printed-order four-bar model

The printed-order first pants has the same second-side seam-three chart.
The late transport on rows 3, 8 and 9 consequently kills the entire core
group in the new model. The geometric peripheral generation of a knot bar
then kills the final bar group as well (X l.761–843).
-/

set_option autoImplicit false

noncomputable section

namespace ExoticS4.KnotBar.PrintedFourBar

open BarPantsCollar BarAttachment CableBar ProductBar

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)

local notation "S" => SeamPair.withPrintedSeamZero (FourBarAttachment.seamPair H a b c d)
local notation "ι" => CableHandleAttachment.coreMap H roundedProductBarPiece a b c d taperedEndCollars
local notation "k" => coreMap H J a b c d i j
private theorem lifted_chart (p : Parameters) : ι (barZeroThreePrintedSeamPair.chart p) = (S).chart p := by
  cases p <;> rfl

local notation "comp03" => BarAttachment.mapAlong barZeroThreePrintedSeamPair S J i j ι (lifted_chart H a b c d)

/-- The original physical core is killed on fundamental groups in the
printed-order four-bar space under the three geometric shear identities. -/
theorem map_core_eq_one (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0) :
    PathGroup.map k oBase = 1 := by
  apply MonoidHom.ext
  intro z
  exact FourBarAttachment.core_trivial_of_last_marking H J a b c d i j barZeroThreePrintedSeamPair rfl
    (BarAttachment.coreMap S J i j) comp03
    (BarAttachment.mapAlong_comp_core _ _ _ _ _ _ _) h₁₂ h₄₅ h₀₃ (MonoidHom.id _) z

/-- The final bar inclusion kills every based loop in the physical
bar-03 piece of the printed four-bar attachment. -/
theorem map_finalBar_eq_one (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0)
    (y : J.Bar) : PathGroup.map (barMap S J i j) y = 1 := by
  rw [← BarAttachment.mapAlong_comp_bar barZeroThreePrintedSeamPair S J i j ι (lifted_chart H a b c d)]
  apply FourBarAttachment.bar_image_of_core_trivial
  rw [BarAttachment.mapAlong_comp_core barZeroThreePrintedSeamPair S J i j ι (lifted_chart H a b c d)]
  exact map_core_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃

end ExoticS4.KnotBar.PrintedFourBar
