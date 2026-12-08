import ExoticS4.Lib.HomotopySphere.Finiteness
import ExoticS4.Paper.Manifold.CollaredEndDouble
import ExoticS4.Paper.Manifold.FourBarEuler

/-!
# Rational Euler characteristic of the marked knot bars

The compact double is covered by two open copies of the bar factor. The overlap is its
marked genus-two surface times a real line. Mayer–Vietoris gives finiteness of rational
homology for either copy. In the four-bar exterior only the circle products of the factors
occur, so the exact Euler characteristic of either individual factor is unnecessary
(X l.618–623, 857–869, 902–904).
-/

open Set Topology
open OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar

namespace CollaredGenusTwoEnd

open AugmentedComplex AugmentedComplex.Subcomplex

private theorem exists_euler_of_double_cover {D : Type*} [TopologicalSpace D] {U V : Set D}
    (cover : univ ⊆ interior U ∪ interior V) {c d : ℤ}
    (hc : HasEulerCharacteristic ℚ ↥(U ∩ V) c) (hd : HasEulerCharacteristic ℚ D d) :
    ∃ b, HasEulerCharacteristic ℚ U b := by
  have hd' := (AugmentedComplex.HasEulerCharacteristic.iff_quasiIso
    (quasiIso_of_interior_cover cover)).mpr
    (show AugmentedComplex.HasEulerCharacteristic (chain ℚ D) (1 - d) from hd)
  have h := AugmentedComplex.HasEulerCharacteristic.middle_of_shortExact
    (unionSeq ..) (HasEulerCharacteristic.intersection_record hc) hd'
  let A := (supportedComplex ℚ U).complex
  let B := (supportedComplex ℚ V).complex
  have hfin : A.FiniteHomology := by
    refine ⟨fun n ↦ ?_, h.eventually_vanishes.mono fun _ hn ↦
      AugmentedComplex.HasEulerCharacteristic.vanishes_left hn⟩
    let _ := h.finite n
    let _ := Module.Finite.equiv (directSum.homologyEquiv A B n)
    exact Module.Finite.of_surjective (LinearMap.fst ℚ (A.H n) (B.H n)) LinearMap.fst_surjective
  obtain ⟨b, hb⟩ := AugmentedComplex.HasEulerCharacteristic.exists_characteristic hfin
  refine ⟨1 - b, HasEulerCharacteristic.on_chart.mp ?_⟩
  rwa [show 1 - (1 - b) = b by ring]

variable (H : CollaredGenusTwoEnd)

private def overlapHomeomorph : (H.boundary.carrier × ℝ) ≃ₜ
    ↥(range (OpenGlue.inl H.doubleGlue) ∩ range (OpenGlue.inr H.doubleGlue)) := by
  let e := (OpenGlue.isOpenEmbedding_inl (e := H.doubleGlue)).comp H.isOpenEmbedding_collar
  refine e.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ?_)
  rw [range_comp, OpenGlue.range_inl_inter_range_inr, H.doubleGlue_source,
    ← H.collar.image_source_eq_target, H.collar_source, image_univ]

/-- A marked bar factor with closed outward rays has finite rational Euler characteristic. -/
theorem exists_hasEulerCharacteristic (h : H.IsClosedRays) :
    ∃ e, HasEulerCharacteristic ℚ H.carrier e := by
  let _ : T2Space H.Double := H.double_t2Space h
  let _ : CompactSpace H.Double := H.double_compactSpace
  let _ := OpenGlue.chartedSpace (H := ℂ × ℝ) H.doubleGlue
  let _ := H.double_isManifold
  let e := H.doubleGlue
  have ho : HasEulerCharacteristic ℚ ↥(range (OpenGlue.inl e) ∩ range (OpenGlue.inr e)) (-2) :=
    (HasEulerCharacteristic.homeomorph (Homeomorph.prodComm ℝ H.boundary.carrier)
      (euler_contractibleFactor H.boundary.euler)).homeomorph (overlapHomeomorph H)
  have hcover : univ ⊆ interior (range (OpenGlue.inl e)) ∪ interior (range (OpenGlue.inr e)) := by
    rw [OpenGlue.isOpenEmbedding_inl.isOpen_range.interior_eq,
      OpenGlue.isOpenEmbedding_inr.isOpen_range.interior_eq, OpenGlue.range_inl_union_range_inr]
  obtain ⟨d, hd⟩ := AugmentedComplex.HasEulerCharacteristic.exists_characteristic
    (HomotopySphere.finiteHomology_of_manifold 𝓘(ℝ, ℂ × ℝ) (X := H.Double))
  have hD : HasEulerCharacteristic ℚ H.Double (1 - d) := by
    change (chain ℚ H.Double).HasEulerCharacteristic (1 - (1 - d))
    rwa [show 1 - (1 - d) = d by ring]
  obtain ⟨b, hb⟩ := exists_euler_of_double_cover hcover ho hD
  exact ⟨b, hb.homeomorph OpenGlue.isOpenEmbedding_inl.isEmbedding.toHomeomorph.symm⟩

end CollaredGenusTwoEnd

namespace FourBarAttachment

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

/-- The same closed-ray hypotheses used for Hausdorffness provide all rational Euler
finiteness needed for the four-bar exterior. -/
theorem hasEulerCharacteristic_of_closedRays (h₁₂ : H₁₂.space.IsClosedRays)
    (h₀₃ : H₀₃.space.IsClosedRays) :
    HasEulerCharacteristic ℚ (Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) 2 := by
  obtain ⟨_, e₁₂⟩ := H₁₂.space.exists_hasEulerCharacteristic h₁₂
  obtain ⟨_, e₀₃⟩ := H₀₃.space.exists_hasEulerCharacteristic h₀₃
  exact hasEulerCharacteristic H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ e₁₂ e₀₃

end FourBarAttachment

end ExoticS4.KnotBar
