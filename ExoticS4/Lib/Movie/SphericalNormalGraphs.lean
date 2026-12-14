/- Smooth framed normal graphs of spherical links (F l.596–598, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.NormalTubeTranslation
public import ExoticS4.Lib.Movie.DisjointTubeMotions
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic

/-!
# Simultaneous normal translations of the actual spherical link

The tubes and positive radii are constructed from the original link. Every
smooth section within the stated radius has one simultaneous smooth ambient
comparison, retaining the original circle parameter and the full ordered normal
equation on a neighbourhood. No polygon rounding or normal-graph assertion
about the selected inscribed polygons is inferred from tube containment.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalLinkCircles

open Set Function TauCeti Manifold
open scoped Manifold ContDiff Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "J" => ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, E2)

variable (L : FramedLink) (p : LinkPole L)

/-- Pull the entire original ordered defining equation through a smooth ambient
motion. This retains its full germ, including values off the link (F l.1272–1283). -/
def transportedEquation (Φ : Diffeotopy (𝓡 3) ∞ E3) (t : unitInterval) (y : E3) : E2 :=
  p.equation (Φ.symm (t, y))

/-- The transported equation agrees exactly with the original equation along
all trajectories, including off the carrier (F l.1272–1283). -/
theorem transportedEquation_on_motion (Φ : Diffeotopy (𝓡 3) ∞ E3)
    (t : unitInterval) (x : E3) :
    transportedEquation L p Φ t (Φ (t, x)) = p.equation x :=
  congrArg p.equation (Φ.symm_apply_mk_apply t x)

/-- The actual moving component is in the zero set of the transported original
equation (F l.1272–1283). -/
theorem transportedEquation_zero (Φ : Diffeotopy (𝓡 3) ∞ E3)
    (i : Fin (count L)) (t : unitInterval) (z : Circle) :
    transportedEquation L p Φ t (Φ (t, projected L p i z)) = 0 :=
  (transportedEquation_on_motion L p Φ t _).trans
    (congrFun (equation_comp_projected L p i) z)

/-- The transported equation is jointly smooth in time and space near every
point of the moving component, including the time ends (F l.1272–1283). -/
theorem smooth_transportedEquation_joint (Φ : Diffeotopy (𝓡 3) ∞ E3)
    (i : Fin (count L)) (t : unitInterval) (z : Circle) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E2) ∞
      (fun y : unitInterval × E3 => transportedEquation L p Φ y.1 y.2)
      (t, Φ (t, projected L p i z)) := by
  have hbase : ContMDiffAt (𝓡 3) 𝓘(ℝ, E2) ∞ p.equation
      (Φ.symm (t, Φ (t, projected L p i z))) := by
    simpa only [Φ.symm_apply_mk_apply] using
      (p.contDiffAt_equation (projected_mem L p i z)).contMDiffAt
  exact hbase.comp (t, Φ (t, projected L p i z))
    (contMDiff_snd.comp Φ.symm.toDiffeomorph.contMDiff).contMDiffAt

/-- Smoothness of the transported equation near every point of the moving
original component, in the ambient smooth structure (F l.1272–1283). -/
theorem smooth_transportedEquation (Φ : Diffeotopy (𝓡 3) ∞ E3)
    (i : Fin (count L)) (t : unitInterval) (z : Circle) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, E2) ∞ (transportedEquation L p Φ t)
      (Φ (t, projected L p i z)) := by
  have hslice : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y => Φ.symm (t, y)) := by
    exact (Φ.timeSlice t).symm.contMDiff.congr (fun y => (Φ.symm_timeSlice_apply t y).symm)
  have hbase : ContMDiffAt (𝓡 3) 𝓘(ℝ, E2) ∞ p.equation
      (Φ.symm (t, Φ (t, projected L p i z))) := by
    simpa only [Φ.symm_apply_mk_apply] using
      (p.contDiffAt_equation (projected_mem L p i z)).contMDiffAt
  exact hbase.comp (Φ (t, projected L p i z)) hslice.contMDiffAt

/-- The transported original equation is a submersion on every moving
component, so its ordered framing never degenerates (F l.1272–1283). -/
theorem regular_transportedEquation (Φ : Diffeotopy (𝓡 3) ∞ E3)
    (i : Fin (count L)) (t : unitInterval) (z : Circle) :
    IsRegularPoint (𝓡 3) 𝓘(ℝ, E2) (transportedEquation L p Φ t)
      (Φ (t, projected L p i z)) := by
  have hbase : IsRegularPoint (𝓡 3) 𝓘(ℝ, E2) p.equation
      ((Φ.timeSlice t).symm (Φ (t, projected L p i z))) := by
    simpa only [Φ.symm_timeSlice_apply, Φ.symm_apply_mk_apply] using
      (isRegularPoint_iff_surjective_fderiv.mpr (surjective_framingDerivative L p i z))
  exact IsRegularPoint.congr_of_eventuallyEq
    (hbase.comp (((Φ.timeSlice t).symm.isLocalDiffeomorph _).isRegularPoint (by simp)))
    (.of_forall fun y => congrArg p.equation (Φ.symm_timeSlice_apply t y).symm)

/-- The disjoint original framed tubes contain positive uniform normal discs
on each component, and retain a smooth inverse (F l.596–598, 1272–1283). -/
theorem exists_uniform_componentCoordinates :
    ∃ τ : Fin (count L) → PartialDiffeomorph J (𝓡 3) (Circle × E2) E3 ∞,
    ∃ R : Fin (count L) → ℝ,
      (∀ i, 0 < R i ∧ univ ×ˢ Metric.closedBall (0 : E2) (R i) ⊆ (τ i).source ∧
        (∀ z, τ i (z, 0) = projected L p i z) ∧
        ∀ w ∈ (τ i).source, p.equation (τ i w) = w.2) ∧
      Pairwise (fun i j => Disjoint (τ i).target (τ j).target) := by
  obtain ⟨τ, hτ, hdisj⟩ := exists_disjoint_componentCoordinates L p
  choose R hRpos hR using fun i => exists_uniformNormalDisc (X := Circle) isCompact_univ
    (τ i).open_source (fun z _ => (hτ i).1 z)
  exact ⟨τ, R, fun i => ⟨hRpos i, hR i, (hτ i).2.1, (hτ i).2.2⟩, hdisj⟩

/-- Every small smooth normal section of the actual link has one simultaneous
smooth ambient comparison. Agreement holds on positive normal discs, with the
original oriented circle parameters unchanged. Pulling the original normal
equation back by the inverse motion gives exactly the ordered disc coordinate
throughout those discs (F l.596–598, 1189–1195, 1272–1283). -/
theorem exists_framedNormalTranslations :
    ∃ τ : Fin (count L) → PartialDiffeomorph J (𝓡 3) (Circle × E2) E3 ∞,
    ∃ R : Fin (count L) → ℝ,
      (∀ i, 0 < R i ∧ univ ×ˢ Metric.closedBall (0 : E2) (R i) ⊆ (τ i).source ∧
        (∀ z, τ i (z, 0) = projected L p i z) ∧
        ∀ w ∈ (τ i).source, p.equation (τ i w) = w.2) ∧
      Pairwise (fun i j => Disjoint (τ i).target (τ j).target) ∧
      ∀ s : Fin (count L) → C^∞⟮𝓡 1, Circle; 𝓘(ℝ, E2), E2⟯,
        (∀ i z, ‖s i z‖ ≤ R i / 4) →
        ∃ Φ : Diffeotopy (𝓡 3) ∞ E3, ∃ K : Set E3, IsCompact K ∧
          (∀ t y, y ∉ K → Φ (t, y) = y) ∧
          (∀ t y, (∀ i, y ∉ (τ i).target) → Φ (t, y) = y) ∧
          (∀ i t z v, ‖v‖ ≤ R i / 4 → Φ (t, τ i (z, v)) =
            τ i (z, v + (unitInterval.smoothTransition t : ℝ) • s i z)) ∧
          ∀ i t z v, ‖v‖ ≤ R i / 4 →
            transportedEquation L p Φ t
              (τ i (z, v + (unitInterval.smoothTransition t : ℝ) • s i z)) = v := by
  obtain ⟨τ, R, hτ, hdisj⟩ := exists_uniform_componentCoordinates L p
  refine ⟨τ, R, hτ, hdisj, fun s hs => ?_⟩
  choose Ψ K hK hout hfix hform using fun i =>
    NormalTubeTranslation.exists_relativeTranslation (a := R i / 4) (r := R i / 2)
      (by linarith [(hτ i).1]) (τ i) (s i)
      (fun _ hx => (hτ i).2.1 ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩)
      (fun z => by linarith [hs i z, (hτ i).1])
  obtain ⟨Φ, C, hC, hCout, hmatch, hΦfix⟩ := exists_simultaneous_diffeotopy
    (fun i => (τ i).target) hdisj Ψ (fun i => ⟨K i, hK i, hout i⟩) hfix
  have hsource (i : Fin (count L)) (z : Circle) (v : E2) (hv : ‖v‖ ≤ R i / 4) :
      (z, v) ∈ (τ i).source := (hτ i).2.1 ⟨mem_univ _, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          (show ‖v‖ ≤ R i from by linarith [(hτ i).1])⟩
  have hcombined (i : Fin (count L)) (t : unitInterval) (z : Circle) (v : E2)
      (hv : ‖v‖ ≤ R i / 4) : Φ (t, τ i (z, v)) =
        τ i (z, v + (unitInterval.smoothTransition t : ℝ) • s i z) :=
    (hmatch i t _ ((τ i).map_source (hsource i z v hv))).trans (hform i t z v hv)
  exact ⟨Φ, C, hC, hCout, hΦfix, hcombined, fun i t z v hv =>
    (congrArg p.equation
      ((congrArg (fun y => Φ.symm (t, y)) (hcombined i t z v hv)).symm.trans
        (Φ.symm_apply_mk_apply t (τ i (z, v))))).trans
          ((hτ i).2.2.2 (z, v) (hsource i z v hv))⟩

end ExoticS4.Movie.SphericalLinkCircles
