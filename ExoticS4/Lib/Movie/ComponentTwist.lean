/-
Single-component normal twist realization (F l.582–586, 596–598).
-/
module

public import ExoticS4.Lib.Movie.LinkGaugeExtension
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Twisting an arbitrary actual component

A smooth circle parametrization gives a unit phase on its original component,
extended by one on every other component. Its radial gauge extension realizes
integer normal twists while retaining the full normal germ near the other
components. This does not yet construct twists fixing prescribed arcs on the
chosen component, or compare framings with the blackboard ledger.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti
open scoped Manifold ContDiff Topology

/-- The complex unit circle has real codimension one. -/
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

variable (L : FramedLink) (x : linkSupport L)

/-- The original link atlas is used throughout the componentwise phase construction. -/
local instance : ChartedSpace (Fin 1 → ℝ) (linkSupport L) := framedLinkChartedSpace L
/-- The original spherical link is smooth. -/
local instance : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (linkSupport L) := isManifold_framedLink L
/-- The chosen component inherits the original link atlas. -/
local instance : ChartedSpace (Fin 1 → ℝ) (linkComponent L x) := linkComponentChartedSpace L x
/-- The chosen original component is smooth. -/
local instance : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (linkComponent L x) := isManifold_linkComponent L x

variable (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓘(ℝ, Fin 1 → ℝ)⟯ (linkComponent L x))

open Classical in
/-- The circle phase on one actual component, and one on all other components. -/
def componentPhase (y : linkSupport L) : ℂ :=
  if hy : y ∈ linkComponent L x then (e.symm ⟨y, hy⟩ : ℂ) else 1

/-- On the chosen component, the phase is the original inverse circle parameter. -/
@[simp] theorem componentPhase_coe (y : linkComponent L x) :
    componentPhase L x e y = (e.symm y : ℂ) := by
  simp [componentPhase, y.property]

/-- Every other actual component has unit phase. -/
theorem componentPhase_of_notMem {y : linkSupport L} (hy : y ∉ linkComponent L x) :
    componentPhase L x e y = 1 := by
  simp [componentPhase, hy]

/-- Along the original circle parametrization, the phase is exactly degree one. -/
@[simp] theorem componentPhase_apply (z : Circle) :
    componentPhase L x e (e z) = (z : ℂ) := by
  simp

/-- The componentwise phase has unit norm everywhere on the actual link. -/
theorem norm_componentPhase (y : linkSupport L) : ‖componentPhase L x e y‖ = 1 := by
  simp only [componentPhase]
  split_ifs <;> simp

/-- The phase is identically one on a link neighbourhood of each other component. -/
theorem eventually_componentPhase_eq_one {y : linkSupport L} (hy : y ∉ linkComponent L x) :
    componentPhase L x e =ᶠ[𝓝 y] fun _ => 1 :=
  Filter.Eventually.mono (isClosed_connectedComponent.isOpen_compl.mem_nhds hy)
    fun _ hz => componentPhase_of_notMem L x e hz

/-- Componentwise circle phases are smooth on the entire original link, since
original components are both open and closed. -/
theorem contMDiff_componentPhase :
    ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℂ) ∞ (componentPhase L x e) := by
  intro y
  by_cases hy : y ∈ linkComponent L x
  · have hs : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℂ) ∞
        (componentPhase L x e ∘ (Subtype.val : linkComponent L x → linkSupport L)) := by
      simpa only [Function.comp_def, componentPhase_coe] using
        ((show ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) from
          contMDiff_coe_sphere).comp e.symm.contMDiff)
    exact ((isLocalDiffeomorph_subtype_val (n := ∞)
      (⟨y, hy⟩ : linkComponent L x)).contMDiffAt_comp_iff le_rfl).mp (hs _)
  · exact contMDiffAt_const.congr_of_eventuallyEq (eventually_componentPhase_eq_one L x e hy)

/-- The constructed circle phase never vanishes. -/
theorem componentPhase_ne_zero (y : linkSupport L) : componentPhase L x e y ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_componentPhase L x e y).trans_ne one_ne_zero)

/-- F l.596–598: any chosen actual circle component admits a degree-one radial
unit gauge, whose integer twists preserve the full normal germ near every other
component. The inverse exponent in `NormalGauge.twist` rotates the dual normal
vector frame positively. No protected arcs on the chosen component are assumed. -/
theorem exists_componentTwistGauge :
    ∃ g : NormalGauge L,
      (∀ z : Circle, g.value (linkComponentInclusion L x (e z)) = (z : ℂ)) ∧
      (∀ y : E4, ‖g.value y‖ = 1) ∧
      ∀ (y : linkSupport L), y ∉ linkComponent L x → ∀ n : ℤ,
        (g.twist n).f =ᶠ[𝓝 (y : E4)] L.f := by
  let : Nonempty (linkSupport L) := ⟨x⟩
  obtain ⟨g, hg, hrange, hconst⟩ := exists_normalGauge_of_contMDiff L
    (componentPhase L x e) (contMDiff_componentPhase L x e) (componentPhase_ne_zero L x e)
  refine ⟨g, ?_, ?_, ?_⟩
  · exact fun z => by simpa only [linkComponentInclusion, componentPhase_apply] using hg (e z)
  · intro y
    obtain ⟨z, hz⟩ := hrange (mem_range_self y)
    simpa only [hz] using norm_componentPhase L x e z
  · intro y hy n
    filter_upwards [hconst y 1 (eventually_componentPhase_eq_one L x e hy)] with w hw
    exact g.eqOn_twist_f n (U := {v | g.value v = 1}) (fun _ hv => hv) hw

/-- The actual defining differential along the chosen component has exactly the
inverse integer-power multiplier. This records the full ordered framing change. -/
theorem fderiv_twist_component (g : NormalGauge L)
    (hg : ∀ z : Circle, g.value (linkComponentInclusion L x (e z)) = (z : ℂ))
    (n : ℤ) (z : Circle) :
    fderiv ℝ (g.twist n).f (linkComponentInclusion L x (e z)) =
      (normalMul ((z : ℂ) ^ (-n))).comp
        (fderiv ℝ L.f (linkComponentInclusion L x (e z))) := by
  simpa only [hg z] using g.fderiv_twist n
    (y := linkComponentInclusion L x (e z)) (hy := (e z).val.property.1)

/-- The normal rotation on an arbitrary actual component is the same degree-n
loop as the explicit standard model, read in its chosen circle parameter. -/
theorem coe_normalRotationLoop_component (g : NormalGauge L)
    (hg : ∀ z : Circle, g.value (linkComponentInclusion L x (e z)) = (z : ℂ))
    (n : ℤ) (t : unitInterval) :
    (normalRotationLoop n t : ℂ) =
      g.value (linkComponentInclusion L x (e (Circle.expLoop t))) ^ n := by
  simp [normalRotationLoop, hg]

/-- Every actual component has an oriented circle and a radial unit twist gauge;
no parametrization or manifold orientation is supplied as a hypothesis. -/
theorem exists_oriented_componentTwistGauge :
    ∃ (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓘(ℝ, Fin 1 → ℝ)⟯ (linkComponent L x)) (g : NormalGauge L),
      e 1 = ⟨x, mem_connectedComponent⟩ ∧
      (∀ z, TauCeti.Manifold.Orientation.IsOrientationPreservingAt circleOrientation
        (linkComponentOrientation L x) e z) ∧
      (∀ z : Circle, g.value (linkComponentInclusion L x (e z)) = (z : ℂ)) ∧
      (∀ y : E4, ‖g.value y‖ = 1) ∧
      ∀ (y : linkSupport L), y ∉ linkComponent L x → ∀ n : ℤ,
        (g.twist n).f =ᶠ[𝓝 (y : E4)] L.f := by
  obtain ⟨e, he, ho⟩ := exists_circleParametrization L x
  obtain ⟨g, hg⟩ := exists_componentTwistGauge L x e
  exact ⟨e, g, he, ho, hg⟩

end ExoticS4.Movie
