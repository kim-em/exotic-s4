import ExoticS4.Paper.Manifold.SatelliteActualPreferredTransitionWitness
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualOuterLevelGraphs
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusBoundary

/-!
# Smooth outer levels of the actual preferred transition

The rim-corrected boundary comparison gives the exact parametrized outer
circles of the common smooth cylinder (X, §2.2, lines 652–656, and §2.4,
lines 864–883).
-/

open Function Manifold Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

open private preferredTransitionCuffCoordinates_local from
  ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualOuterLevelGraphs
open private latitudeEmbedding from
  ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusBoundary

variable {p : ℕ} {hp : Odd p}

/-- The compact bar atlas used at the outer levels (X, §2.4, lines 856–859). -/
local instance outerLevelsBarCharts : ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

/-- The smooth compact bar (X, §2.4, lines 861–867). -/
local instance outerLevelsBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

/-- Its smooth intrinsic boundary (X, §2.4, lines 861–867). -/
local instance outerLevelsBoundaryManifold : IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- Given a preferred transition in a common smooth cylinder and either signed
outer level, the circle parametrization is a smooth embedding
(X, §2.2, lines 652–656, and §2.4,
lines 864–883). -/
theorem ActualPreferredTransitionWitness.exists_smoothOuterLevel
    (A : ActualPreferredTransitionWitness p hp) (t : ℝ) (ht : |t| = A.reference.R) :
    ∃ f : SmoothEmbedding (𝓡 1) ((𝓡 1).prod 𝓘(ℝ)) ∞ Circle (Circle × ℝ),
      ∀ w, f w = preferredTransitionCuffCoordinates A.E (w, t) := by
  obtain ⟨U, houter, hgerm⟩ := A.outerGerms
  let g := latitudeEmbedding t
  let C := preferredTransitionCuffCoordinates A.E
  have htL := ht.trans_lt A.reference.radius_lt
  have hC (w : Circle) : IsLocalDiffeomorphAt cuffModel cuffModel ∞ C (g w) := by
    let q : preferredTransitionCuffBuffer A.reference.L := ⟨(w, t), htL⟩
    let x := cuffInclusion 2 (w, t)
    let y := A.T' x
    have hy := hgerm y (houter (w, t) ht)
    have hx : A.Q.homeomorph.symm y = x := hy.1.trans (A.T'.symm_apply_apply x)
    have hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ A.T' (A.T'.symm y) :=
      (A.T'.symm_apply_apply x).symm ▸ A.hLocal (w, t) ht
    have hQ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ A.Q.homeomorph x :=
      hx ▸ hy.isLocalDiffeomorphAt_iff.mpr hT
    exact preferredTransitionCuffCoordinates_local A.reference.c A.Q.homeomorph A.E
      A.hE A.hEeq q hQ
  let F : Circle → Circle × ℝ := C ∘ g
  have hF : ContMDiff (𝓡 1) cuffModel ∞ F :=
    fun w ↦ (hC w).contMDiffAt.comp w g.contMDiff.contMDiffAt
  have hinj : Injective F := by
    intro w z he
    have he' : A.E ⟨(w, t), htL⟩ = A.E ⟨(z, t), htL⟩ := by
      exact (preferredTransitionCuffCoordinates_val A.E ⟨(w, t), htL⟩).symm.trans
        (he.trans (preferredTransitionCuffCoordinates_val A.E ⟨(z, t), htL⟩))
    exact congrArg (fun q : preferredTransitionCuffBuffer A.reference.L ↦ q.val.1)
      (A.hE.injective he')
  have himm : IsImmersion (𝓡 1) cuffModel ∞ F :=
    hF.isImmersion_of_injective_mfderiv (by simp) fun w ↦
      injective_mfderiv_comp (f := g) (g := C)
        ((hC w).isInvertible_mfderiv (by simp)).injective
        (g.isImmersion.mfderiv_injective (by simp) w)
  have hemb := (hF.continuous.isClosedEmbedding hinj).isEmbedding
  exact ⟨.ofIsSmoothEmbedding F ⟨himm, hemb⟩, fun _ ↦ rfl⟩

end ExoticS4.KnotBar.Satellite
