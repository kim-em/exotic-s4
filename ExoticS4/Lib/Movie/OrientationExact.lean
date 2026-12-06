/-
Continuity of exact-sequence orientations (F l.596-598).
-/
module

public import TauCeti.Analysis.Normed.Module.Orientation
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Continuity of tangent-first exact-sequence orientations

The kernel orientation varies locally constantly when the exact maps are
continuous in fixed linear coordinates. This is the coordinate calculation used
to orient the actual regular-level surface atlas (F l.596-598).
-/

@[expose] public noncomputable section

open Set Filter Module
open scoped Topology

namespace ExoticS4.Movie

section Linear

variable {U V N : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
  {J : U →ₗ[ℝ] V} {D : V →ₗ[ℝ] N}

/-- An exact inclusion identifies its source with the kernel of its quotient map. -/
def exactKernelEquiv (hi : Function.Injective J) (he : Function.Exact J D) :
    U ≃ₗ[ℝ] LinearMap.ker D :=
  (LinearEquiv.ofInjective J hi).trans (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp he).symm)

/-- The kernel identification keeps the original inclusion on vectors. -/
@[simp] theorem exactKernelEquiv_coe (hi : Function.Injective J) (he : Function.Exact J D)
    (u : U) : (exactKernelEquiv hi he u : V) = J u := rfl

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ N]

/-- Identifying an exact source with the kernel preserves its induced orientation. -/
theorem map_exactKernelEquiv_shortExactLeft
    (hi : Function.Injective J) (he : Function.Exact J D) (hs : Function.Surjective D)
    {a c : ℕ} (ha : finrank ℝ U = a) (hc : finrank ℝ N = c)
    (ov : Orientation ℝ V (Fin (a + c))) (on : Orientation ℝ N (Fin c)) :
    Orientation.map (Fin a) (exactKernelEquiv hi he)
        (Orientation.shortExactLeft hi he hs ha hc ov on) =
      Orientation.shortExactLeft (LinearMap.ker D).subtype_injective
        (LinearMap.exact_subtype_ker_map D) hs
        ((exactKernelEquiv hi he).finrank_eq.symm.trans ha) hc ov on := by
  symm
  apply (Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _).mpr
  simpa only [Orientation.map_refl, Equiv.refl_apply,
    Orientation.shortExact_shortExactLeft] using
    (Orientation.map_shortExact hi he hs ha hc (LinearMap.ker D).subtype_injective
      (LinearMap.exact_subtype_ker_map D) hs (exactKernelEquiv hi he)
      (LinearEquiv.refl ℝ V) (LinearEquiv.refl ℝ N) rfl rfl
      (Orientation.shortExactLeft hi he hs ha hc ov on) on).symm

omit [FiniteDimensional ℝ V] in
/-- Transport all three terms of a short exact sequence before inducing its
left orientation, or transport the induced orientation afterwards. -/
theorem map_shortExactLeft
    {U' V' N' : Type*} [AddCommGroup U'] [Module ℝ U'] [AddCommGroup V'] [Module ℝ V']
    [AddCommGroup N'] [Module ℝ N'] [FiniteDimensional ℝ U'] [FiniteDimensional ℝ N']
    {J' : U' →ₗ[ℝ] V'} {D' : V' →ₗ[ℝ] N'}
    (hi : Function.Injective J) (he : Function.Exact J D) (hs : Function.Surjective D)
    (hi' : Function.Injective J') (he' : Function.Exact J' D') (hs' : Function.Surjective D')
    {a c : ℕ} (ha : finrank ℝ U = a) (hc : finrank ℝ N = c)
    (eU : U ≃ₗ[ℝ] U') (eV : V ≃ₗ[ℝ] V') (eN : N ≃ₗ[ℝ] N')
    (hJ : J' ∘ₗ eU = eV ∘ₗ J) (hD : D' ∘ₗ eV = eN ∘ₗ D)
    (ov : Orientation ℝ V (Fin (a + c))) (on : Orientation ℝ N (Fin c)) :
    Orientation.map (Fin a) eU (Orientation.shortExactLeft hi he hs ha hc ov on) =
      Orientation.shortExactLeft hi' he' hs' (eU.finrank_eq.symm.trans ha)
        (eN.finrank_eq.symm.trans hc) (Orientation.map (Fin (a + c)) eV ov)
        (Orientation.map (Fin c) eN on) := by
  symm
  apply (Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _).mpr
  simpa only [Orientation.shortExact_shortExactLeft] using
    (Orientation.map_shortExact hi he hs ha hc hi' he' hs' eU eV eN hJ hD
      (Orientation.shortExactLeft hi he hs ha hc ov on) on).symm

omit [FiniteDimensional ℝ V] in
/-- Changing tangent and ambient coordinates while keeping the ordered normal
coordinate unchanged preserves the induced tangent orientation. -/
theorem map_shortExactLeft_sameNormal
    {U' V' : Type*} [AddCommGroup U'] [Module ℝ U'] [AddCommGroup V'] [Module ℝ V']
    [FiniteDimensional ℝ U'] {J' : U' →ₗ[ℝ] V'} {D' : V' →ₗ[ℝ] N}
    (hi : Function.Injective J) (he : Function.Exact J D) (hs : Function.Surjective D)
    (hi' : Function.Injective J') (he' : Function.Exact J' D') (hs' : Function.Surjective D')
    {a c : ℕ} (ha : finrank ℝ U = a) (hc : finrank ℝ N = c)
    (eU : U ≃ₗ[ℝ] U') (eV : V ≃ₗ[ℝ] V')
    (hJ : J' ∘ₗ eU = eV ∘ₗ J) (hD : D' ∘ₗ eV = D)
    (ov : Orientation ℝ V (Fin (a + c))) (on : Orientation ℝ N (Fin c)) :
    Orientation.map (Fin a) eU (Orientation.shortExactLeft hi he hs ha hc ov on) =
      Orientation.shortExactLeft hi' he' hs' (eU.finrank_eq.symm.trans ha) hc
        (Orientation.map (Fin (a + c)) eV ov) on := by
  simpa only [Orientation.map_refl, Equiv.refl_apply] using
    map_shortExactLeft hi he hs hi' he' hs' ha hc eU eV (LinearEquiv.refl ℝ N) hJ hD ov on

end Linear

section Continuous

variable {U V N : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ N]

/-- Kernel orientations in a continuously varying exact sequence, read on its
fixed source model, are locally constant. -/
theorem eventually_shortExactLeft_eq_of_continuousAt
    {X : Type*} [TopologicalSpace X] {x₀ : X}
    {j : X → U →L[ℝ] V} {d : X → V →L[ℝ] N}
    (hj : ContinuousAt j x₀) (hd : ContinuousAt d x₀)
    (hi₀ : Function.Injective (j x₀))
    (he₀ : Function.Exact (j x₀).toLinearMap (d x₀).toLinearMap)
    (hs₀ : Function.Surjective (d x₀))
    {a c : ℕ} (ha : finrank ℝ U = a) (hc : finrank ℝ N = c)
    (b : Basis (Fin a) ℝ U)
    (ov : Orientation ℝ V (Fin (a + c))) (on : Orientation ℝ N (Fin c)) :
    ∀ᶠ x in 𝓝 x₀,
      ∀ (hi : Function.Injective (j x))
        (he : Function.Exact (j x).toLinearMap (d x).toLinearMap)
        (hs : Function.Surjective (d x)),
      Orientation.shortExactLeft hi he hs ha hc ov on =
        Orientation.shortExactLeft hi₀ he₀ hs₀ ha hc ov on := by
  have hv : Tendsto (fun x i => j x (b i)) (𝓝 x₀) (𝓝 fun i => j x₀ (b i)) :=
    tendsto_pi_nhds.mpr fun i => (hj.clm_apply continuousAt_const).tendsto
  have h := Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    hd hs₀ (b.map (exactKernelEquiv hi₀ he₀)) hv hc ov on
  filter_upwards [h] with x hx
  intro hi he hs
  have hx' := hx hs ((exactKernelEquiv hi he).finrank_eq.symm.trans ha)
    (b.map (exactKernelEquiv hi he)) (fun _ => rfl)
  simp only [Basis.orientation_map, ← map_exactKernelEquiv_shortExactLeft
    hi he hs ha hc ov on,
    ← map_exactKernelEquiv_shortExactLeft hi₀ he₀ hs₀ ha hc ov on,
    Equiv.apply_eq_iff_eq] at hx'
  exact (b.eq_iff_eq_orientation_iff _ _).mpr (by simpa only [eq_comm] using hx')

end Continuous

end ExoticS4.Movie
