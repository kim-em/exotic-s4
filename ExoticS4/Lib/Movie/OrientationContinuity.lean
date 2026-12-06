/-
The continuous tangent-first orientation of a regular sheet (F l.596-598).
-/
module

public import ExoticS4.Lib.Movie.SurfaceOrientation
public import ExoticS4.Lib.Movie.OrientationExact
public import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Orienting the actual regular-level surface

The ambient orientation and the original ordered normal defining map determine
an orientation of the actual surface manifold. The short-exact-sequence
orientations are locally constant in tangent-bundle charts, so this is a manifold
orientation, including on the uncut continuation through input boundaries.
-/

@[expose] public noncomputable section

open Set Filter Module
open scoped Topology

namespace ExoticS4.Movie.RegularPatch

section Manifold

open Bundle TauCeti
open scoped Manifold ContDiff

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {S : SurfaceData W} (P : RegularPatch S) (hcover : S.carrier ⊆ P.domain)

/-- The tangent-first orientations are locally constant in tangent-bundle charts. -/
theorem eventually_mapOrientation_tangentOrientationAt_eq
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (a : S.carrier) :
    letI := P.chartedSpaceOfCover hcover
    haveI := P.isManifoldOfCover hcover
    ∀ᶠ x in 𝓝 a,
      ∀ hx : x ∈ (trivializationAt (Fin 2 → ℝ) (TangentSpace 𝓘(ℝ, Fin 2 → ℝ)) a).baseSet,
        (trivializationAt (Fin 2 → ℝ) (TangentSpace 𝓘(ℝ, Fin 2 → ℝ)) a).mapOrientation
          (Fin 2) hx (P.tangentOrientationAt hcover o x) =
        (trivializationAt (Fin 2 → ℝ) (TangentSpace 𝓘(ℝ, Fin 2 → ℝ)) a).mapOrientation
          (Fin 2) (FiberBundle.mem_baseSet_trivializationAt' a)
            (P.tangentOrientationAt hcover o a) := by
  let := P.chartedSpaceOfCover hcover
  have := P.isManifoldOfCover hcover
  let e := trivializationAt (Fin 2 → ℝ) (TangentSpace 𝓘(ℝ, Fin 2 → ℝ)) a
  let e' := trivializationAt E4 (TangentSpace (𝓡 4)) (a : W)
  let j := inTangentCoordinates 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) id
    (Subtype.val : S.carrier → W)
    (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : S.carrier → W)) a
  let d : S.carrier → E4 →L[ℝ] E2 :=
    (inTangentCoordinates (𝓡 4) 𝓘(ℝ, E2) id S.f
      (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f) (a : W)) ∘ Subtype.val
  have hj : ContinuousAt j a :=
    (((P.isSmoothEmbeddingOfCover hcover).contMDiff a).mfderiv_const
      (m := 0) (by simp)).continuousAt
  have hd : ContinuousAt d a :=
    (((P.smoothOfCover hcover a a.property).mfderiv_const (m := 0) (by simp)).continuousAt).comp
      continuous_subtypeVal.continuousAt
  have hjread (x : S.carrier) (hx : x ∈ e.baseSet) (hx' : (x : W) ∈ e'.baseSet) :
      j x = (e'.continuousLinearEquivAt ℝ (x : W) hx' : TangentSpace (𝓡 4) (x : W) →L[ℝ] E4).comp
        ((mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : S.carrier → W) x).comp
          ((e.continuousLinearEquivAt ℝ x hx).symm : (Fin 2 → ℝ) →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x)) :=
    ContinuousLinearMap.inCoordinates_eq hx hx'
  have hdread (x : S.carrier) (hx' : (x : W) ∈ e'.baseSet) :
      d x = (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : W)).comp
        ((e'.continuousLinearEquivAt ℝ (x : W) hx').symm : E4 →L[ℝ]
          TangentSpace (𝓡 4) (x : W)) := by
    simp only [d, Function.comp_apply, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      TangentBundle.continuousLinearMapAt_model_space, ContinuousLinearMap.one_def,
      e', id_eq, Trivialization.symm_continuousLinearEquivAt_eq']
    rfl
  have hi (x : S.carrier) (hx : x ∈ e.baseSet) (hx' : (x : W) ∈ e'.baseSet) :
      Function.Injective (j x) :=
    (hjread x hx hx').symm ▸ (e'.continuousLinearEquivAt ℝ (x : W) hx').injective.comp
      (((P.isSmoothEmbeddingOfCover hcover).isImmersion.mfderiv_injective (by simp) x).comp
        (e.continuousLinearEquivAt ℝ x hx).symm.injective)
  have hs (x : S.carrier) (hx' : (x : W) ∈ e'.baseSet) : Function.Surjective (d x) :=
    (hdread x hx').symm ▸
      (isRegularPoint_iff.mp (P.regularOfCover hcover x x.property)).comp
        (e'.continuousLinearEquivAt ℝ (x : W) hx').symm.surjective
  have he (x : S.carrier) (hx : x ∈ e.baseSet) (hx' : (x : W) ∈ e'.baseSet) :
      Function.Exact (j x).toLinearMap (d x).toLinearMap := by
    rw [hjread x hx hx', hdread x hx']
    exact (LinearEquiv.precomp_exact_iff_exact
      (e := (e.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv)).mpr
      ((LinearEquiv.conj_exact_iff_exact _ _
        (e'.continuousLinearEquivAt ℝ (x : W) hx').toLinearEquiv).mpr
          (P.tangent_normal_exact hcover x))
  have hread (x : S.carrier) (hx : x ∈ e.baseSet) (hx' : (x : W) ∈ e'.baseSet) :
      e.mapOrientation (Fin 2) hx (P.tangentOrientationAt hcover o x) =
        Orientation.shortExactLeft (hi x hx hx') (he x hx hx') (hs x hx')
          (by simp) (by simp) (e'.mapOrientation (Fin 4) hx' (o.orientationAt (x : W)))
          RegularPatch.normalOrientation := by
    convert
      (map_shortExactLeft_sameNormal
        (J := (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : S.carrier → W) x).toLinearMap)
        (D := (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : W)).toLinearMap)
        (J' := (j x).toLinearMap) (D' := (d x).toLinearMap)
        ((P.isSmoothEmbeddingOfCover hcover).isImmersion.mfderiv_injective (by simp) x)
        (P.tangent_normal_exact hcover x)
        (isRegularPoint_iff.mp (P.regularOfCover hcover x x.property))
        (hi x hx hx') (he x hx hx') (hs x hx') (by simp) (by simp)
        (e.continuousLinearEquivAt ℝ x hx).toLinearEquiv
        (e'.continuousLinearEquivAt ℝ (x : W) hx').toLinearEquiv
        (LinearMap.ext fun v => by simp [hjread x hx hx', e.symm_apply_apply_mk hx])
        (LinearMap.ext fun v => by
          change d x ((e'.continuousLinearEquivAt ℝ (x : W) hx') v) =
            mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : W) v
          exact (congrArg (fun D : E4 →L[ℝ] E2 =>
            D ((e'.continuousLinearEquivAt ℝ (x : W) hx') v)) (hdread x hx')).trans
              (congrArg (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : W))
                ((e'.continuousLinearEquivAt ℝ (x : W) hx').symm_apply_apply v)))
        (o.orientationAt (x : W)) RegularPatch.normalOrientation) using 1
    · simp only [RegularPatch.tangentOrientationAt, Trivialization.mapOrientation_apply,
        Trivialization.continuousLinearEquivAt_toLinearEquiv]
    · simp only [Trivialization.mapOrientation_apply,
        Trivialization.continuousLinearEquivAt_toLinearEquiv]
      rfl
  have ha : a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' a
  have ha' : (a : W) ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' (a : W)
  have h := eventually_shortExactLeft_eq_of_continuousAt hj hd
    (hi a ha ha') (he a ha ha') (hs a ha') (by simp) (by simp)
    (Pi.basisFun ℝ (Fin 2)) (e'.mapOrientation (Fin 4) ha' (o.orientationAt (a : W)))
    RegularPatch.normalOrientation
  have ho := (continuous_subtypeVal.tendsto a).eventually
    (o.toVectorBundleOrientation.eventually_mapOrientation_eq o.card_eq e' ha')
  simp only [Manifold.Orientation.toVectorBundleOrientation_apply] at ho
  filter_upwards [h, ho, (continuous_subtypeVal.tendsto a).eventually
    (e'.open_baseSet.mem_nhds ha')] with x hx hox hx' hxsrc
  rw [hread x hxsrc hx', hread a ha ha', hox hx']
  exact hx (hi x hxsrc hx') (he x hxsrc hx') (hs x hx')

/-- F l.596-598: the pointwise tangent-first orientations form an actual manifold
orientation, with no compactness or auxiliary metric hypothesis. -/
def tangentOrientation (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) :
    letI := P.chartedSpaceOfCover hcover
    TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 2 → ℝ) S.carrier (Fin 2) :=
  letI := P.chartedSpaceOfCover hcover
  haveI := P.isManifoldOfCover hcover
  TauCeti.Manifold.Orientation.ofVectorBundleOrientation
    (Pi.basisFun ℝ (Fin 2)).orientation (by simp)
    ⟨P.tangentOrientationAt hcover o, P.eventually_mapOrientation_tangentOrientationAt_eq hcover o⟩

/-- The continuous orientation is exactly the original tangent-first orientation
at every actual carrier point. -/
@[simp] theorem orientationAt_tangentOrientation
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) :
    letI := P.chartedSpaceOfCover hcover
    haveI := P.isManifoldOfCover hcover
    ∀ x : S.carrier, (P.tangentOrientation hcover o).orientationAt x =
      P.tangentOrientationAt hcover o x :=
  letI := P.chartedSpaceOfCover hcover
  haveI := P.isManifoldOfCover hcover
  fun x => TauCeti.Manifold.Orientation.orientationAt_ofVectorBundleOrientation
    (Pi.basisFun ℝ (Fin 2)).orientation (by simp) _ x

/-- The constructed manifold orientation is the only one with the prescribed
pointwise tangent-first orientations. -/
theorem tangentOrientation_unique
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) :
    letI := P.chartedSpaceOfCover hcover
    haveI := P.isManifoldOfCover hcover
    ∀ q : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 2 → ℝ) S.carrier (Fin 2),
      (∀ x, q.orientationAt x = P.tangentOrientationAt hcover o x) →
        q = P.tangentOrientation hcover o :=
  letI := P.chartedSpaceOfCover hcover
  haveI := P.isManifoldOfCover hcover
  fun _ h => TauCeti.Manifold.Orientation.ext fun x =>
    (h x).trans (P.orientationAt_tangentOrientation hcover o x).symm

end Manifold

end ExoticS4.Movie.RegularPatch

namespace ExoticS4.Movie.RegularContinuation

open TauCeti
open scoped Manifold ContDiff

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {S : SurfaceData W} {hole : Set W}

/-- F l.596-598: the uncut continuation carries the continuous orientation induced
by the ambient orientation and the unchanged ordered defining differential.
This does not install an atlas on the punctured carrier. -/
def orientation (C : RegularContinuation S hole)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) :
    letI := C.chartedSpace
    TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 2 → ℝ) C.sheet.carrier (Fin 2) :=
  C.regularPatch.tangentOrientation C.sheet_cover o

end ExoticS4.Movie.RegularContinuation
