import ExoticS4.Paper.Manifold.SatelliteStandardBoundary
import ExoticS4.Paper.Manifold.SatelliteIntrinsicSelfCollars

/-!
# The standard genus-two model on the intrinsic compact satellite bar boundary

The topological comparison retains both planar pants placements, every central
circle, and the full exterior polar annulus after applying the physical drilling
homeomorphism (X l.652–656, 864–883).
-/

open Set Topology
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
open DrilledTube CutPants StandardMarking

/-- The intrinsic compact bar boundary is homeomorphic to the standard compact
genus-two surface. The drilling map sends the specified pants and cuffs to the
same physical placements as the planar comparison, including the exterior annulus. -/
theorem exists_intrinsicStandardBoundary (p : ℕ) (hp : Odd p) (n : ℤ) :
    ∃ (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ)), (∀ b, E b 0=0 ∧ E b 1=1) ∧
      ∀ s : I, ∃ H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp),
        (∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
          ((normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))).symm z.val).val) ∧
        (∀ (r : Fin 3) (w : Circle), physicalBar p hp (H (markedCuff r w)).val =
          (threeCuffs p hp n s r (modelCuffPhase p hp n r w)).val) ∧
        ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val = (polarCollar p hp n s x).val := by
  obtain ⟨E,hE,h⟩ := exists_standardBoundaryHomeomorph p hp n
  refine ⟨E,hE,?_⟩
  intro s
  obtain ⟨H,hp',hc,he⟩ := h s
  let B := physicalBoundary p hp
  have hb (x : boundaryFaces p hp) : physicalBar p hp (B.symm x).val = x.val :=
    congrArg Subtype.val (B.apply_symm_apply x)
  exact ⟨H.trans B.symm,fun i z ↦ (hb _).trans (congrArg Subtype.val (hp' i z)),
    fun r w ↦ (hb _).trans (congrArg Subtype.val (hc r w)),
    fun x ↦ (hb _).trans (congrArg Subtype.val (he x))⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
