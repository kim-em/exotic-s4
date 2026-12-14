import ExoticS4.Paper.Manifold.CollaredEndEuler
import ExoticS4.Paper.Manifold.FourBarSmoothAtlas
import ExoticS4.Paper.Manifold.PrintedFourBarHausdorff

/-!
# Smooth atlas and Euler characteristic of the printed four-bar exterior

Bars 12 and 45 and the tapered cable retain their common manifold atlas.
The final attachment uses the actual printed seam pair, with smooth
inclusions of the original core and the final bar. Its Euler characteristic
is two by the same open gluing calculation (X l.619–656, 705–715).
-/

set_option autoImplicit false

noncomputable section

open Topology OAI.AlgebraicTopology.AugmentedSingular
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.PrintedFourBar

open BarAttachment BarFourModel BarPantsCollar ProductBar

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)

local notation "K" => roundedProductBarPiece
local notation "S" => SeamPair.withPrintedSeamZero (FourBarAttachment.seamPair H a b c d)
local notation "Y" => Space H J a b c d i j
local notation "ι" => CableHandleAttachment.coreMap H K a b c d CableBar.taperedEndCollars

private theorem seamPair_smooth :
    letI := CableHandleAttachment.taperedChartedSpace H K a b c d
    ContMDiff model (𝓡 4) ∞ (S).chart ∧
      ContMDiffOn (𝓡 4) model ∞ (S).chart.symm (S).chart.target := by
  let _ := coreChartedSpace
  let _ := CableHandleAttachment.taperedChartedSpace H K a b c d
  let _ := CableHandleAttachment.taperedIsManifold H K a b c d
  have h := CableHandleAttachment.tapered_core_isLocalDiffeomorph H K a b c d
  have Hs := barZeroThreePrintedSeamPair_smooth
  have ho : IsOpenEmbedding ι := OpenGlue.isOpenEmbedding_inl.comp
    ((BarAttachment.isOpenEmbedding_core _ K c d).comp
      (BarAttachment.isOpenEmbedding_core _ H a b))
  refine ⟨h.contMDiff.comp (core_seam_smooth _ Hs.1), ?_⟩
  have he : (S).chart = barZeroThreePrintedSeamPair.chart.trans (ho.toOpenPartialHomeomorph ι) :=
    (OpenPartialHomeomorph.trans_assoc _ _ _).symm
  rw [he]
  exact (core_seam_symm_smooth _ Hs.2).comp' (inverse_chart_smooth ho h)

/-- The actual printed exterior carries the open-gluing atlas in real
dimension four (X l.619–656). -/
@[instance_reducible] def chartedSpace : ChartedSpace Four Y :=
  letI := CableHandleAttachment.taperedChartedSpace H K a b c d
  BarFourModel.chartedSpace S J i j

/-- Smoothness of the printed four-bar exterior, with both seam charts in
the same atlas (X l.619–656). -/
theorem isManifold :
    letI := chartedSpace H J a b c d i j
    IsManifold (𝓡 4) ∞ Y :=
  letI := CableHandleAttachment.taperedChartedSpace H K a b c d
  letI := CableHandleAttachment.taperedIsManifold H K a b c d
  BarFourModel.isManifold S J i j (seamPair_smooth H a b c d).1 (seamPair_smooth H a b c d).2

/-- Sector coordinates from the original core give local smooth
coordinates in the printed exterior (X l.658–709). -/
theorem core_isLocalDiffeomorph :
    letI := coreChartedSpace
    letI := chartedSpace H J a b c d i j
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (coreMap H J a b c d i j) := by
  let _ := coreChartedSpace
  let _ := CableHandleAttachment.taperedChartedSpace H K a b c d
  let _ := CableHandleAttachment.taperedIsManifold H K a b c d
  let _ : ChartedSpace Four (OpenGlue (attachment S J i j)) := chartedSpace H J a b c d i j
  have h := seamPair_smooth H a b c d
  intro x
  exact (CableHandleAttachment.tapered_core_isLocalDiffeomorph H K a b c d x).comp
    (hg := BarFourModel.isLocalDiffeomorph_core S J i j h.1 h.2 _)

/-- Sector coordinates in bar 03 enter the same printed exterior by a
local diffeomorphism (X l.658–709). -/
theorem finalBar_isLocalDiffeomorph :
    letI := barChartedSpace J
    letI := chartedSpace H J a b c d i j
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (barMap S J i j) :=
  letI := CableHandleAttachment.taperedChartedSpace H K a b c d
  letI := CableHandleAttachment.taperedIsManifold H K a b c d
  let h := seamPair_smooth H a b c d
  BarFourModel.isLocalDiffeomorph_bar S J i j h.1 h.2

/-- The actual printed exterior has rational Euler characteristic two
under the same closed-ray conditions used for Hausdorffness
(X l.705–715). -/
theorem hasEulerCharacteristic_of_closedRays (hH : H.space.IsClosedRays)
    (hJ : J.space.IsClosedRays) : HasEulerCharacteristic ℚ Y 2 := by
  obtain ⟨_, h₁₂⟩ := H.space.exists_hasEulerCharacteristic hH
  obtain ⟨_, h₀₃⟩ := J.space.exists_hasEulerCharacteristic hJ
  exact barAttachment_hasEulerCharacteristic S J i j
    (CableHandleAttachment.euler_rounded_tapered H a b c d h₁₂) h₀₃

end ExoticS4.KnotBar.PrintedFourBar
