/-
Regular-level charts for the actual Lasagna surface germs (F l.582-598).
-/
module

public import ExoticS4.Lib.Movie.Germs
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Surface germs as embedded regular levels

The existing surface data need only be smooth near their carrier. A `RegularPatch`
restricts to an open ambient domain on which its zero level is exactly the surface.
TauCeti supplies the atlas, smooth embedding and tangent-kernel identification.

For a filling with input holes, these are interior patches: the domain must avoid
those holes. A boundary point requires the separate radial collar dictionary.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Manifold ContDiff Topology

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]

/-- A regular defining equation on an open domain for the actual surface carrier.
The map is the supplied germ `S.f`, so the normal framing is retained verbatim. -/
structure RegularPatch (S : SurfaceData W) where
  domain : TopologicalSpace.Opens W
  zero_iff : ∀ x : domain, S.f x = 0 ↔ (x : W) ∈ S.carrier
  smooth : ∀ x : domain, ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ S.f (x : W)
  regular : ∀ x : domain, S.f x = 0 → IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) S.f (x : W)

variable {S : SurfaceData W} {hole : Set W}

/-- F l.582-598: the smooth interior of a collared filling has regular-level patches.
The closure condition prevents treating a boundary point as a boundaryless surface. -/
theorem exists_regularPatch (hS : IsFramedSurface S hole) {x : W}
    (hx : x ∈ S.carrier) (hxh : x ∉ closure hole) :
    ∃ P : RegularPatch S, x ∈ P.domain := by
  obtain ⟨U, hU, hSU, hgood⟩ := hS.exists_open_germ
  refine ⟨{ domain := ⟨U ∩ (closure hole)ᶜ, hU.inter isClosed_closure.isOpen_compl⟩
            zero_iff := fun y => ⟨fun hy => ((hgood y y.property.1).2 hy).resolve_right
              (fun hh => y.property.2 (subset_closure hh)), hS.f_eq_zero _⟩
            smooth := fun y => (hgood y y.property.1).1
            regular := fun y hy => isRegularPoint_iff.mpr (hS.submersion y
              (((hgood y y.property.1).2 hy).resolve_right
                (fun hh => y.property.2 (subset_closure hh)))) }, ⟨hSU hx, hxh⟩⟩

namespace RegularPatch

variable (P : RegularPatch S)

/-- The actual part of the surface in the ambient patch, with its subspace topology. -/
abbrev Carrier := {x : P.domain // (x : W) ∈ S.carrier}

/-- Its regular-level description changes no points and no topology. -/
def levelHomeomorph : P.Carrier ≃ₜ {x : P.domain // S.f x = 0} where
  toFun x := ⟨x.val, (P.zero_iff x.val).mpr x.property⟩
  invFun x := ⟨x.val, (P.zero_iff x.val).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

/-- Restrict the supplied germ to the open ambient patch. -/
theorem smooth_restrict (x : P.domain) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ (fun y : P.domain => S.f y) x := by
  exact (P.smooth x).comp x contMDiff_subtypeVal.contMDiffAt

/-- Zero is a regular value on the patch, though the global defining map may have
unrelated zeroes or fail to be smooth away from the original surface. -/
theorem regularValue : IsRegularValue (𝓡 4) 𝓘(ℝ, E2)
    (fun y : P.domain => S.f y) 0 := by
  exact isRegularValue_iff.mpr fun x hx =>
    (P.regular x hx).comp (isRegularPoint_subtype_val x)

/-- The surface atlas is TauCeti's regular-level atlas, pulled back by the identity
on points. The model is two-dimensional; no new implicit-function proof is needed. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (Fin 2 → ℝ) P.Carrier :=
  letI := regularLevelChartedSpace (fun x _ => (P.smooth_restrict x).of_le (by simp))
    P.regularValue (show Module.finrank ℝ E4 - Module.finrank ℝ E2 = 2 by simp)
  P.levelHomeomorph.pullbackChartedSpace

variable [IsManifold (𝓡 4) ∞ W]

/-- The actual surface patch is a smooth two-manifold. -/
theorem isManifold : letI := P.chartedSpace
    IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ P.Carrier := by
  let := regularLevelChartedSpace (fun x _ => (P.smooth_restrict x).of_le (by simp))
    P.regularValue (show Module.finrank ℝ E4 - Module.finrank ℝ E2 = 2 by simp)
  have := isManifold_regularLevel (m := ∞) (by simp)
    (fun x _ => P.smooth_restrict x) P.regularValue (by simp :
      Module.finrank ℝ E4 - Module.finrank ℝ E2 = 2)
  exact P.levelHomeomorph.pullback_isManifold 𝓘(ℝ, Fin 2 → ℝ) ∞

/-- The surface patch includes smoothly in the original ambient four-manifold. -/
theorem isSmoothEmbedding : letI := P.chartedSpace
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞
      (fun x : P.Carrier => (x.val : W)) := by
  let := regularLevelChartedSpace (fun x _ => (P.smooth_restrict x).of_le (by simp))
    P.regularValue (show Module.finrank ℝ E4 - Module.finrank ℝ E2 = 2 by simp)
  let := P.chartedSpace
  have := P.isManifold
  have hpre := isImmersion_comp_diffeomorph (P.levelHomeomorph.pullbackDiffeomorph
    𝓘(ℝ, Fin 2 → ℝ) ∞)
    (isSmoothEmbedding_coe_regularLevel (m := ∞) (by simp)
      (fun x _ => P.smooth_restrict x) P.regularValue
      (by simp : Module.finrank ℝ E4 - Module.finrank ℝ E2 = 2)).isImmersion
  rw [Homeomorph.coe_pullbackDiffeomorph] at hpre
  exact ⟨isImmersion_isLocalDiffeomorphAt_comp
    (fun x => isLocalDiffeomorph_subtype_val (I := 𝓡 4) (n := ∞)
      (U := P.domain) (P.levelHomeomorph x).val) hpre,
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal⟩

/-- The tangent plane of the actual surface is exactly the kernel of the supplied
normal defining differential (F l.596-598). -/
theorem range_mfderiv : letI := P.chartedSpace
    ∀ x : P.Carrier,
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (fun y : P.Carrier => (y.val : W)) x).range =
        (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x.val : W)).ker := by
  let := P.chartedSpace
  have := P.isManifold
  exact fun x => (P.regular x.val ((P.zero_iff x.val).mpr x.property)).range_mfderiv_eq_ker_mfderiv
    (Filter.Eventually.of_forall fun y : P.Carrier => (P.zero_iff y.val).mpr y.property)
    (P.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x) (by simp)

end RegularPatch

end ExoticS4.Movie
