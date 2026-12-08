/-
Immersions of the closed 3-ball obtained from local diffeomorphisms of its ambient space.
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Hemisphere
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Inclusion
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Immersions of the closed ball through its ambient space

The inclusion of the closed unit ball `D₃` into `E₃` is an immersion of a manifold with boundary
(`ExoticS4.Annular.isImmersion_closedBall_val`): inverse stereographic projection of the doubled
ball is a hemisphere of `S³`, and the stereographic chart reads it back as `y ↦ 2 y`.

Postcomposing an immersion into `E₃` with a local diffeomorphism `E₃ → N` at a point sent to the
interior of `N` gives an immersion, also when `N` has a different model with corners
(`ExoticS4.Annular.isImmersionAt_comp_of_isLocalDiffeomorphAt`). The charts are transported by
hand: a translation along the boundary of the half-space moves the base point of the normal form
off the origin, and a linear change of coordinates then moves it into the interior of the range
of the model of `N`.

Consequently a map of `E₃` that is an injective local diffeomorphism near `D₃` restricts to a
smooth embedding of `D₃` (`ExoticS4.Annular.isSmoothEmbedding_comp_val`). This applies to the
straight line from a map whose derivative stays close to an invertible linear map `B` to `B`
itself (`ExoticS4.Annular.isSmoothEmbedding_straightLine`).
-/

@[expose] public noncomputable section

open Set Function Topology Manifold TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace ExoticS4.Annular

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : E₃) 1

local instance : Fact (Module.finrank ℝ E₃ = 3) := ⟨finrank_euclideanSpace_fin⟩

/-- The `4`-dimensional Euclidean space has dimension `3 + 1`. -/
local instance factFinrankFour : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The north pole of `S³`. -/
private def northPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The orthonormal basis of the equatorial hyperplane used by the stereographic chart. -/
private def equatorBasis :
    OrthonormalBasis (Fin 3) ℝ (ℝ ∙ (northPole : EuclideanSpace ℝ (Fin 4)))ᗮ :=
  OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere northPole)

/-- The equatorial isometric embedding of `E₃` into `ℝ⁴`. -/
private def equator : E₃ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ℝ ∙ (northPole : EuclideanSpace ℝ (Fin 4)))ᗮ.subtypeₗᵢ.comp
    equatorBasis.repr.symm.toLinearIsometry

/-- The equator is orthogonal to the north pole. -/
private theorem inner_northPole_equator (x : E₃) :
    ⟪(northPole : EuclideanSpace ℝ (Fin 4)), equator x⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.1 (equatorBasis.repr.symm x).property

/-- The hemisphere map of the equator is inverse stereographic projection of the doubled point. -/
private theorem hemisphere_eq_stereoInvFun (x : D₃) :
    equator.closedBallHemisphereMap northPole inner_northPole_equator x =
      stereoInvFun (norm_eq_of_mem_sphere northPole)
        ((2 : ℝ) • equatorBasis.repr.symm (x : E₃)) := by
  have hw : ‖((2 : ℝ) • equatorBasis.repr.symm (x : E₃) :
      (ℝ ∙ (northPole : EuclideanSpace ℝ (Fin 4)))ᗮ)‖ = 2 * ‖(x : E₃)‖ := by
    rw [norm_smul, LinearIsometryEquiv.norm_map]; norm_num
  have hι : (((2 : ℝ) • equatorBasis.repr.symm (x : E₃) :
      (ℝ ∙ (northPole : EuclideanSpace ℝ (Fin 4)))ᗮ) : EuclideanSpace ℝ (Fin 4)) =
      (2 : ℝ) • equator x := rfl
  apply Subtype.ext
  rw [LinearIsometry.coe_closedBallHemisphereMap_apply, stereoInvFun_apply, hw, hι]
  simp only [smul_smul, smul_add]
  congr 1 <;> congr 1 <;> field_simp <;> ring

/-- The stereographic chart reads the hemisphere map of the equator as `y ↦ 2 y`. -/
private theorem stereographic'_hemisphere (x : D₃) :
    stereographic' 3 northPole (equator.closedBallHemisphereMap northPole
      inner_northPole_equator x) = (2 : ℝ) • (x : E₃) := by
  have key : stereographic (norm_eq_of_mem_sphere northPole)
      (equator.closedBallHemisphereMap northPole inner_northPole_equator x) =
      (2 : ℝ) • equatorBasis.repr.symm (x : E₃) := by
    rw [hemisphere_eq_stereoInvFun]
    exact stereo_right_inv (norm_eq_of_mem_sphere northPole) _
  change equatorBasis.repr (stereographic (norm_eq_of_mem_sphere northPole)
      (equator.closedBallHemisphereMap northPole inner_northPole_equator x)) = _
  rw [key, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.apply_symm_apply]

/-- **The inclusion of the closed unit ball into `E₃` is an immersion**, including at the points
of the boundary sphere. -/
theorem isImmersion_closedBall_val :
    IsImmersion (𝓡∂ 3) 𝓘(ℝ, E₃) ∞ (Subtype.val : D₃ → E₃) := by
  set h := equator.closedBallHemisphereMap northPole inner_northPole_equator
  have hh : IsImmersion (𝓡∂ 3) (𝓡 3) ∞ h :=
    equator.isImmersion_closedBallHemisphereMap (v := northPole) inner_northPole_equator
  have hst : stereographic' 3 northPole ∈ IsManifold.maximalAtlas (𝓡 3) ∞
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    IsManifold.subset_maximalAtlas ⟨northPole, rfl⟩
  have h₁ : IsImmersion (𝓡∂ 3) (𝓡 3) ∞ (stereographic' 3 northPole ∘ h) :=
    isImmersion_isLocalDiffeomorphAt_comp (fun x ↦
      (stereographic' 3 northPole).isLocalDiffeomorphAt_of_mem_maximalAtlas hst (by
        rw [stereographic'_source, mem_compl_singleton_iff,
          show h x = _ from hemisphere_eq_stereoInvFun x]
        exact stereoInvFun_ne_north_pole _ _)) hh
  let e : E₃ ≃L[ℝ] E₃ :=
    (LinearEquiv.smulOfNeZero ℝ E₃ (2⁻¹ : ℝ) (by norm_num)).toContinuousLinearEquiv
  have h₂ := isImmersion_isLocalDiffeomorphAt_comp
    (fun _ ↦ e.toDiffeomorph.isLocalDiffeomorph _) h₁
  convert h₂ using 1
  funext x
  simp [e, stereographic'_hemisphere, h, smul_smul]

section CrossModel

variable {E G P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  [TopologicalSpace P] [ChartedSpace G P]

/-- The inverse of a model with corners on the interior of its range, as an open partial
homeomorphism. -/
def interiorModelSymm (J : ModelWithCorners ℝ E G) : OpenPartialHomeomorph E G where
  toFun := J.symm
  invFun := J
  source := interior (range J)
  target := J ⁻¹' interior (range J)
  map_source' x hx := by
    rw [mem_preimage, J.right_inv (interior_subset hx)]
    exact hx
  map_target' _ hx := hx
  left_inv' x hx := J.right_inv (interior_subset hx)
  right_inv' x _ := J.left_inv x
  open_source := isOpen_interior
  open_target := isOpen_interior.preimage J.continuous
  continuousOn_toFun := J.continuousOn_symm.mono interior_subset
  continuousOn_invFun := J.continuous.continuousOn

omit [ChartedSpace G P] in
/-- The forward map of `interiorModelSymm` is the inverse of the model. -/
@[simp]
theorem coe_interiorModelSymm (J : ModelWithCorners ℝ E G) : ⇑(interiorModelSymm J) = J.symm :=
  rfl

/-- A partial diffeomorphism from a manifold to its model vector space, followed by the inverse
of the model on the interior of its range, is a chart of the maximal atlas. -/
theorem trans_interiorModelSymm_mem_maximalAtlas {J : ModelWithCorners ℝ E G}
    [IsManifold J ∞ P] (Ξ : PartialDiffeomorph J 𝓘(ℝ, E) P E ∞) :
    Ξ.toOpenPartialHomeomorph ≫ₕ interiorModelSymm J ∈ IsManifold.maximalAtlas J ∞ P := by
  have h₁ : ⇑(Ξ.toOpenPartialHomeomorph ≫ₕ interiorModelSymm J) = J.symm ∘ Ξ := rfl
  have h₂ : ⇑(Ξ.toOpenPartialHomeomorph ≫ₕ interiorModelSymm J).symm =
      Ξ.symm ∘ J := rfl
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · rw [OpenPartialHomeomorph.trans_source, PartialDiffeomorph.toOpenPartialHomeomorph_source, h₁]
    exact J.contMDiffOn_symm.comp (Ξ.contMDiffOn.mono inter_subset_left)
      fun q hq ↦ interior_subset (s := range J) hq.2
  · rw [OpenPartialHomeomorph.trans_target, h₂]
    refine Ξ.symm.contMDiffOn.comp J.contMDiff.contMDiffOn fun q hq ↦ ?_
    have := hq.2
    rwa [mem_preimage, PartialDiffeomorph.toOpenPartialHomeomorph_target] at this

end CrossModel

section Translation

/-- Translation of the half-space by a vector parallel to its boundary. -/
def halfSpaceTranslate (a : E₃) (ha : a 0 = 0) (z : EuclideanHalfSpace 3) :
    EuclideanHalfSpace 3 :=
  ⟨z.val + a, by simpa [ha] using z.property⟩

/-- The translation of the half-space reads as a translation in the model. -/
theorem halfSpaceTranslate_val (a : E₃) (ha : a 0 = 0) (z : EuclideanHalfSpace 3) :
    (halfSpaceTranslate a ha z).val = z.val + a :=
  rfl

/-- Translations of the half-space parallel to its boundary are smooth. -/
theorem contMDiff_halfSpaceTranslate (a : E₃) (ha : a 0 = 0) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (halfSpaceTranslate a ha) := by
  have h : halfSpaceTranslate a ha = (𝓡∂ 3).symm ∘ fun z ↦ (𝓡∂ 3) z + a := by
    funext z
    rw [Function.comp_apply, modelWithCornersEuclideanHalfSpace_apply,
      modelWithCornersEuclideanHalfSpace_symm_apply_of_le (x := z.val + a)
        (halfSpaceTranslate a ha z).property]
    rfl
  rw [h]
  exact (𝓡∂ 3).contMDiffOn_symm.comp_contMDiff ((𝓡∂ 3).contMDiff.add contMDiff_const)
    fun z ↦ ⟨halfSpaceTranslate a ha z, rfl⟩

/-- Translation of the half-space parallel to its boundary, as a homeomorphism. -/
def halfSpaceTranslateHomeomorph (a : E₃) (ha : a 0 = 0) :
    EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 where
  toFun := halfSpaceTranslate a ha
  invFun := halfSpaceTranslate (-a) (by simp [ha])
  left_inv z := Subtype.ext (by simp [halfSpaceTranslate_val])
  right_inv z := Subtype.ext (by simp [halfSpaceTranslate_val])
  continuous_toFun := (contMDiff_halfSpaceTranslate a ha).continuous
  continuous_invFun := (contMDiff_halfSpaceTranslate (-a) (by simp [ha])).continuous

end Translation

section Composition

variable {G P : Type*} [TopologicalSpace G] [TopologicalSpace P] [ChartedSpace G P]
  {J : ModelWithCorners ℝ E₃ G} [IsManifold J ∞ P]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A nonempty open subset of `E₃` contains a nonzero vector. -/
theorem exists_ne_zero_mem_of_isOpen {s : Set E₃} (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ z ∈ s, z ≠ 0 := by
  obtain ⟨q, hq⟩ := hne
  by_cases hq0 : q = 0
  · subst hq0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs 0 hq
    refine ⟨(ε / 2) • EuclideanSpace.single 0 1, hball ?_, ?_⟩
    · have hn : ‖(ε / 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = ε / 2 := by
        simp [norm_smul, hε.le]
      rw [Metric.mem_ball, dist_zero_right, hn]
      exact half_lt_self hε
    · refine smul_ne_zero (half_pos hε).ne' ?_
      simp
  · exact ⟨q, hq, hq0⟩

/-- **Postcomposing with a local diffeomorphism across models.** If `g : M → E₃` is an immersion
at `y` of a manifold modelled on the half-space, and `k : E₃ → P` is a local diffeomorphism at
`g y` onto a manifold with an arbitrary model `J`, sending `g y` to an interior point, then
`k ∘ g` is an immersion at `y`. -/
theorem isImmersionAt_comp_of_isLocalDiffeomorphAt {g : M → E₃} {k : E₃ → P} {y : M}
    (hg : IsImmersionAt (𝓡∂ 3) 𝓘(ℝ, E₃) ∞ g y)
    (hk : IsLocalDiffeomorphAt 𝓘(ℝ, E₃) J ∞ k (g y)) (hint : J.IsInteriorPoint (k (g y))) :
    IsImmersionAt (𝓡∂ 3) J ∞ (k ∘ g) y := by
  have h := hg.isImmersionAtOfComplement_complement
  have hcont : ContinuousAt (k ∘ g) y := hk.contMDiffAt.continuousAt.comp h.continuousAt
  obtain ⟨Θ, hyΘ, hkΘ⟩ := hk
  set φ := h.domChart with hφ_def
  set χ := h.codChart with hχ_def
  set A := h.equiv with hA_def
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := h.domChart_mem_maximalAtlas
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E₃) ∞ E₃ := h.codChart_mem_maximalAtlas
  have hyφ : y ∈ φ.source := h.mem_domChart_source
  have hgχ : g y ∈ χ.source := h.mem_codChart_source
  -- The normal form of `g` in the charts `φ` and `χ`.
  have hwr : ∀ u ∈ (φ.extend (𝓡∂ 3)).target,
      χ (g ((φ.extend (𝓡∂ 3)).symm u)) = A (u, 0) := fun u hu ↦ by
    simpa using h.writtenInCharts hu
  set u₀ := φ.extend (𝓡∂ 3) y with hu₀_def
  have hu₀ : u₀ ∈ (φ.extend (𝓡∂ 3)).target :=
    (φ.extend _).map_source (by rwa [φ.extend_source])
  have hgy : χ (g y) = A (u₀, 0) := by
    have := hwr u₀ hu₀
    rwa [(φ.extend _).left_inv (by rwa [φ.extend_source])] at this
  -- A translation along the boundary moves the base point of the normal form off the origin.
  set a : E₃ := (‖u₀‖ + 1) • EuclideanSpace.single 1 1 with ha_def
  have ha0 : a 0 = 0 := by simp [a]
  have hua : u₀ + a ≠ 0 := by
    intro h0
    have h1 : u₀ 1 + a 1 = 0 := by simpa using congrArg (fun w : E₃ ↦ w 1) h0
    have h2 : a 1 = ‖u₀‖ + 1 := by simp [a]
    have h3 : |u₀ 1| ≤ ‖u₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u₀ 1
    linarith [neg_abs_le (u₀ 1)]
  set b := A (a, 0) with hb_def
  have hv₀ : A (u₀ + a, 0) ≠ 0 := by
    intro h0
    refine hua (congrArg Prod.fst (A.injective (h0.trans (map_zero A).symm)))
  have hadd : ∀ w : E₃, A (w - a, 0) + b = A (w, 0) := fun w ↦ by
    rw [hb_def, ← map_add, Prod.mk_add_mk, sub_add_cancel, add_zero]
  -- A linear change of coordinates moves the base point into the interior of the model range.
  obtain ⟨z, hzΩ, hz0⟩ : ∃ z ∈ interior (range J), z ≠ 0 :=
    exists_ne_zero_mem_of_isOpen isOpen_interior ⟨_, hint⟩
  obtain ⟨T, hT⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hv₀ hz0
  -- The codomain chart.
  set χ' := χ ≫ₕ (Homeomorph.addRight b).toOpenPartialHomeomorph with hχ'_def
  have hχ'coe : ⇑χ' = fun w ↦ χ w + b := rfl
  have hχ'source : χ'.source = χ.source := by simp [χ']
  have hχ' : χ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E₃) ∞ E₃ := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · rw [hχ'source, hχ'coe]
      exact (contMDiffOn_of_mem_maximalAtlas hχ).add contMDiffOn_const
    · have : ⇑χ'.symm = χ.symm ∘ fun w ↦ w - b := rfl
      rw [this]
      refine (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp
        (contMDiff_id.sub contMDiff_const).contMDiffOn fun w hw ↦ ?_
      simp [χ'] at hw
      simpa [sub_eq_add_neg, Homeomorph.addRight_symm] using hw
  let Ξ : PartialDiffeomorph J 𝓘(ℝ, E₃) P E₃ ∞ :=
    (Θ.symm.trans (χ'.toPartialDiffeomorph hχ')).trans T.toPartialDiffeomorph
  have hΞ : ∀ q, Ξ q = T (χ (Θ.symm q) + b) := fun q ↦ by
    simp only [Ξ, PartialDiffeomorph.coe_trans, ContinuousLinearEquiv.coe_toPartialDiffeomorph,
      OpenPartialHomeomorph.coe_toPartialDiffeomorph, Function.comp_apply, hχ'coe]
  set ψ := Ξ.toOpenPartialHomeomorph ≫ₕ interiorModelSymm J with hψ_def
  have hψ : ψ ∈ IsManifold.maximalAtlas J ∞ P := trans_interiorModelSymm_mem_maximalAtlas Ξ
  -- The points where everything is defined.
  let C : Set M := {y' | y' ∈ φ.source ∧ g y' ∈ Θ.source ∧ g y' ∈ χ.source ∧
    T (χ (g y') + b) ∈ interior (range J)}
  have hC : ∀ y' ∈ C, k (g y') ∈ ψ.source ∧ ψ.extend J (k (g y')) = T (χ (g y') + b) := by
    rintro y' ⟨-, hΘ', hχs, hΩ'⟩
    have hk' : k (g y') = Θ (g y') := hkΘ hΘ'
    have hsymm : Θ.symm (Θ (g y')) = g y' := Θ.left_inv hΘ'
    have hΞ' : Ξ (Θ (g y')) = T (χ (g y') + b) := by rw [hΞ, hsymm]
    rw [hk']
    refine ⟨?_, ?_⟩
    · rw [hψ_def, OpenPartialHomeomorph.trans_source,
        PartialDiffeomorph.toOpenPartialHomeomorph_source]
      refine ⟨?_, ?_⟩
      · simp only [Ξ, PartialDiffeomorph.trans_source, mem_inter_iff, mem_preimage]
        refine ⟨⟨Θ.map_source hΘ', ?_⟩, ?_⟩
        · rw [hsymm]
          have : (χ'.toPartialDiffeomorph hχ').source = χ'.source := by
            exact congrArg PartialEquiv.source (χ'.toPartialDiffeomorph_toPartialEquiv hχ')
          rw [this, hχ'source]
          exact hχs
        · simp
      · rw [mem_preimage, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, hΞ']
        exact hΩ'
    · rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply, hψ_def,
        OpenPartialHomeomorph.coe_trans, Function.comp_apply,
        PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, hΞ', coe_interiorModelSymm,
        J.right_inv (interior_subset hΩ')]
  -- `C` is a neighbourhood of `y`.
  have hCn : C ∈ 𝓝 y := by
    have h1 : φ.source ∈ 𝓝 y := φ.open_source.mem_nhds hyφ
    have h2 : g ⁻¹' Θ.source ∈ 𝓝 y :=
      h.continuousAt.preimage_mem_nhds (Θ.open_source.mem_nhds hyΘ)
    have h3 : g ⁻¹' χ.source ∈ 𝓝 y :=
      h.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hgχ)
    have h4 : (fun y' ↦ T (χ (g y') + b)) ⁻¹' interior (range J) ∈ 𝓝 y := by
      have hc : ContinuousAt (fun y' ↦ T (χ (g y') + b)) y :=
        T.continuous.continuousAt.comp
          (((χ.continuousAt hgχ).comp h.continuousAt).add continuousAt_const)
      refine hc.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
      have := hadd (u₀ + a)
      rw [add_sub_cancel_right] at this
      rw [hgy, this, hT]
      exact hzΩ
    filter_upwards [h1, h2, h3, h4] with y' h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  -- The domain chart, translated along the boundary.
  set φ' := φ ≫ₕ (halfSpaceTranslateHomeomorph a ha0).toOpenPartialHomeomorph with hφ'_def
  have hφ'source : φ'.source = φ.source := by simp [φ']
  have hφ' : φ' ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · have : ⇑φ' = halfSpaceTranslate a ha0 ∘ φ := rfl
      rw [this, hφ'source]
      exact (contMDiff_halfSpaceTranslate a ha0).comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hφ)
    · have : ⇑φ'.symm = φ.symm ∘ halfSpaceTranslate (-a) (by simp [ha0]) := rfl
      rw [this]
      refine (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
        (contMDiff_halfSpaceTranslate (-a) (by simp [ha0])).contMDiffOn fun w hw ↦ ?_
      simp only [φ', OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage] at hw
      exact hw.2
  set S := interior C with hS_def
  have hyS : y ∈ S := mem_interior_iff_mem_nhds.2 hCn
  set φ'' := φ'.restr S with hφ''_def
  have hφ'' : φ'' ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M :=
    restr_mem_maximalAtlas _ hφ' isOpen_interior
  have hyφ'' : y ∈ φ''.source := by
    rw [hφ''_def, OpenPartialHomeomorph.restr_source' _ _ isOpen_interior, hφ'source]
    exact ⟨hyφ, hyS⟩
  refine (IsImmersionAtOfComplement.mk_of_continuousAt hcont (A.trans T) φ'' ψ hyφ''
    (hC y (interior_subset hyS)).1 hφ'' hψ fun u hu ↦ ?_).isImmersionAt
  rw [OpenPartialHomeomorph.extend_target, hφ''_def, OpenPartialHomeomorph.restr_target,
    hS_def, interior_interior] at hu
  obtain ⟨⟨hu₁, hu₂⟩, hu₃⟩ := hu
  have hu0 : 0 ≤ u 0 := by
    rw [range_modelWithCornersEuclideanHalfSpace] at hu₃
    exact hu₃
  have hua0 : 0 ≤ (u - a) 0 := by simpa [ha0] using hu0
  -- The translated chart reads `u` as `u - a` in the original chart.
  have hτs : (halfSpaceTranslateHomeomorph a ha0).symm ((𝓡∂ 3).symm u) =
      (𝓡∂ 3).symm (u - a) := by
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hu0,
      modelWithCornersEuclideanHalfSpace_symm_apply_of_le hua0]
    exact Subtype.ext (by simp [halfSpaceTranslateHomeomorph, halfSpaceTranslate_val,
      sub_eq_add_neg])
  have hτ : (φ'.symm ((𝓡∂ 3).symm u)) = φ.symm ((𝓡∂ 3).symm (u - a)) := by
    simp only [φ', OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, hτs]
  have hmem : u - a ∈ (φ.extend (𝓡∂ 3)).target := by
    rw [OpenPartialHomeomorph.extend_target]
    refine ⟨?_, ?_⟩
    · simp only [φ', OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage] at hu₁
      have := hu₁.2
      rwa [Homeomorph.toOpenPartialHomeomorph_symm_apply, hτs] at this
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact hua0
  have hy' : (φ''.extend (𝓡∂ 3)).symm u = (φ.extend (𝓡∂ 3)).symm (u - a) := by
    simp only [OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, hφ''_def,
      OpenPartialHomeomorph.restr_symm_apply, hτ]
  have hyC : (φ''.extend (𝓡∂ 3)).symm u ∈ C := by
    apply interior_subset (s := C)
    rw [← hS_def, OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, hφ''_def,
      OpenPartialHomeomorph.restr_symm_apply]
    exact hu₂
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, (hC _ hyC).2, hy',
    hwr _ hmem, hadd, Function.comp_apply, ContinuousLinearEquiv.trans_apply]

/-- **Closed balls through local diffeomorphisms of `E₃`.** A map `E₃ → P` which is a local
diffeomorphism at every point of `D₃`, injective on `D₃` and with values in the interior of `P`,
restricts to a smooth embedding of the closed ball. -/
theorem isSmoothEmbedding_comp_val [T2Space P] {k : E₃ → P}
    (hk : ∀ y : D₃, IsLocalDiffeomorphAt 𝓘(ℝ, E₃) J ∞ k y)
    (hint : ∀ y : D₃, J.IsInteriorPoint (k y)) (hinj : InjOn k D₃) :
    IsSmoothEmbedding (𝓡∂ 3) J ∞ (k ∘ (Subtype.val : D₃ → E₃)) := by
  have hcont : Continuous (k ∘ (Subtype.val : D₃ → E₃)) :=
    continuous_iff_continuousAt.2 fun y ↦
      (hk y).contMDiffAt.continuousAt.comp continuous_subtypeVal.continuousAt
  have : CompactSpace D₃ := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨isImmersion_iff_forall_isImmersionAt.2 fun y ↦
    isImmersionAt_comp_of_isLocalDiffeomorphAt
      (isImmersion_iff_forall_isImmersionAt.1 isImmersion_closedBall_val y) (hk y) (hint y),
    (hcont.isClosedEmbedding fun y₁ y₂ h ↦
      Subtype.ext (hinj y₁.property y₂.property h)).isEmbedding⟩

open Classical in
/-- The retraction of `E₃` onto `D₃` which is the identity on `D₃` and sends the rest to `0`. -/
def closedBallRetract (z : E₃) : D₃ :=
  if h : z ∈ D₃ then ⟨z, h⟩ else ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The retraction fixes the points of the closed ball. -/
theorem closedBallRetract_val (y : D₃) : closedBallRetract (y : E₃) = y := by
  simp only [closedBallRetract, dite_eq_left y.property]

/-- A smooth embedding of `D₃` is a local diffeomorphism near the points of the open ball, when
read on `E₃` through the retraction. -/
theorem isLocalDiffeomorphAt_comp_closedBallRetract {e : D₃ → P}
    (he : IsSmoothEmbedding (𝓡∂ 3) J ∞ e) {w : E₃} (hw : ‖w‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E₃) J ∞ (e ∘ closedBallRetract) w := by
  have hball : ∀ z ∈ Metric.ball (0 : E₃) 1,
      ((closedBallRetract z : D₃) : E₃) = z := fun z hz ↦ by
    simp only [closedBallRetract, dite_eq_left (Metric.ball_subset_closedBall hz)]
  have hwb : w ∈ Metric.ball (0 : E₃) 1 := mem_ball_zero_iff.2 hw
  have hπ : ContMDiffOn 𝓘(ℝ, E₃) (𝓡∂ 3) ∞ closedBallRetract (Metric.ball (0 : E₃) 1) := by
    rw [contMDiffOn_iff_comp_subtypeVal_closedBall]
    exact contMDiffOn_id.congr fun z hz ↦ hball z hz
  have hπw : MDifferentiableAt 𝓘(ℝ, E₃) (𝓡∂ 3) closedBallRetract w :=
    (hπ.contMDiffAt (Metric.isOpen_ball.mem_nhds hwb)).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val : D₃ → E₃) (closedBallRetract w) :=
    (isImmersion_closedBall_val.contMDiff _).mdifferentiableAt (by simp)
  have hew : MDifferentiableAt (𝓡∂ 3) J e (closedBallRetract w) :=
    (he.contMDiff _).mdifferentiableAt (by simp)
  refine isLocalDiffeomorphAt_of_injective_mfderiv (he.contMDiff.comp_contMDiffOn hπ)
    Metric.isOpen_ball hwb BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  rw [mfderiv_comp w hew hπw]
  refine (he.isImmersion.mfderiv_injective (by simp) _).comp ?_
  -- The retraction is a right inverse of the inclusion near `w`.
  have heq : (Subtype.val ∘ closedBallRetract : E₃ → E₃) =ᶠ[𝓝 w] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hwb] with z hz
    exact hball z hz
  have hid : mfderiv 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) (Subtype.val ∘ closedBallRetract) w =
      ContinuousLinearMap.id ℝ E₃ := by
    rw [heq.mfderiv_eq]
    exact mfderiv_id
  rw [mfderiv_comp w hval hπw] at hid
  intro v₁ v₂ hv
  have key : ∀ v : TangentSpace 𝓘(ℝ, E₃) w, (v : E₃) =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) Subtype.val (closedBallRetract w)
        (mfderiv 𝓘(ℝ, E₃) (𝓡∂ 3) closedBallRetract w v) := fun v ↦ by
    rw [← ContinuousLinearMap.comp_apply, hid]; rfl
  have h₁ := key v₁
  have h₂ := key v₂
  have hv' : mfderiv 𝓘(ℝ, E₃) (𝓡∂ 3) closedBallRetract w v₁ =
      mfderiv 𝓘(ℝ, E₃) (𝓡∂ 3) closedBallRetract w v₂ := hv
  rw [hv'] at h₁
  exact h₁.trans h₂.symm

/-- **Precomposing a ball with a contraction.** If `e` is a smooth embedding of `D₃` with interior
values, and `ρ : D₃ → D₃` is the restriction of a local diffeomorphism of `E₃` mapping `D₃` into
the open ball, injectively, then `e ∘ ρ` is a smooth embedding. -/
theorem isSmoothEmbedding_comp_of_norm_lt_one [T2Space P] {e : D₃ → P}
    (he : IsSmoothEmbedding (𝓡∂ 3) J ∞ e) (hint : ∀ y, J.IsInteriorPoint (e y))
    {ρ : D₃ → D₃} {ρ' : E₃ → E₃} (hρ : ∀ y, (ρ y : E₃) = ρ' y)
    (hρ' : ∀ y : D₃, IsLocalDiffeomorphAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ∞ ρ' y)
    (hball : ∀ y : D₃, ‖ρ' y‖ < 1) (hinj : Injective ρ) :
    IsSmoothEmbedding (𝓡∂ 3) J ∞ (e ∘ ρ) := by
  have hk : e ∘ ρ = (e ∘ closedBallRetract ∘ ρ') ∘ (Subtype.val : D₃ → E₃) := by
    funext y
    simp only [Function.comp_apply, ← hρ, closedBallRetract_val]
  rw [hk]
  refine isSmoothEmbedding_comp_val (fun y ↦ IsLocalDiffeomorphAt.comp (hf := hρ' y)
    (hg := isLocalDiffeomorphAt_comp_closedBallRetract he (hball y))) (fun y ↦ ?_) ?_
  · simp only [Function.comp_apply, ← hρ, closedBallRetract_val]
    exact hint _
  · intro y₁ hy₁ y₂ hy₂ h
    have h' : e (ρ ⟨y₁, hy₁⟩) = e (ρ ⟨y₂, hy₂⟩) := by
      have h₁ : ρ' y₁ = ρ ⟨y₁, hy₁⟩ := (hρ ⟨y₁, hy₁⟩).symm
      have h₂ : ρ' y₂ = ρ ⟨y₂, hy₂⟩ := (hρ ⟨y₂, hy₂⟩).symm
      simp only [Function.comp_apply, h₁, h₂, closedBallRetract_val] at h
      exact h
    exact congrArg Subtype.val (hinj (he.isEmbedding.injective h'))

/-- The straight line from a map `H` to a linear map `B`, at time `t`. -/
def straightLine (H : E₃ → E₃) (B : E₃ →L[ℝ] E₃) (t : ℝ) (z : E₃) : E₃ :=
  (1 - t) • H z + t • B z

omit [IsManifold J ∞ P] in
/-- The derivative of the straight line is the straight line of the derivatives. -/
theorem hasFDerivAt_straightLine {H : E₃ → E₃} {H' : E₃ →L[ℝ] E₃} {z : E₃}
    (hH : HasFDerivAt H H' z) (B : E₃ →L[ℝ] E₃) (t : ℝ) :
    HasFDerivAt (straightLine H B t) ((1 - t) • H' + t • B) z :=
  (hH.const_smul (1 - t)).add (B.hasFDerivAt.const_smul t)

omit [IsManifold J ∞ P] in
/-- The straight line from a smooth map is smooth. -/
theorem contDiff_straightLine {H : E₃ → E₃} (hH : ContDiff ℝ ∞ H) (B : E₃ →L[ℝ] E₃) (t : ℝ) :
    ContDiff ℝ ∞ (straightLine H B t) :=
  (hH.const_smul (1 - t)).add (B.contDiff.const_smul t)

omit [IsManifold J ∞ P] in
/-- Along the straight line, the distance of the derivative to `B` shrinks. -/
theorem norm_fderiv_straightLine_sub_le {H : E₃ → E₃} (hH : ContDiff ℝ ∞ H)
    (B : E₃ →L[ℝ] E₃) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (z : E₃) :
    ‖fderiv ℝ (straightLine H B t) z - B‖ ≤ ‖fderiv ℝ H z - B‖ := by
  have hd : DifferentiableAt ℝ H z := (hH.differentiable (by simp)) z
  rw [(hasFDerivAt_straightLine hd.hasFDerivAt B t).fderiv]
  have : (1 - t) • fderiv ℝ H z + t • B - B = (1 - t) • (fderiv ℝ H z - B) := by module
  rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

omit [IsManifold J ∞ P] in
/-- A linear map close to an invertible one is injective. -/
theorem injective_of_norm_sub_le (B : E₃ ≃L[ℝ] E₃) {L : E₃ →L[ℝ] E₃} {ε : NNReal}
    (hε : ε < ‖(B.symm : E₃ →L[ℝ] E₃)‖₊⁻¹) (hL : ‖L - B‖ ≤ ε) : Injective L := by
  have hN : ‖(B.symm : E₃ →L[ℝ] E₃)‖₊ * ε < 1 := by
    rcases eq_or_ne ‖(B.symm : E₃ →L[ℝ] E₃)‖₊ 0 with h | h
    · simp [h]
    · calc _ < ‖(B.symm : E₃ →L[ℝ] E₃)‖₊ * ‖(B.symm : E₃ →L[ℝ] E₃)‖₊⁻¹ :=
            mul_lt_mul_of_pos_left hε (pos_iff_ne_zero.2 h)
        _ = 1 := mul_inv_cancel₀ h
  have hN' : ‖(B.symm : E₃ →L[ℝ] E₃)‖ * ε < 1 := by exact_mod_cast hN
  refine (injective_iff_map_eq_zero L).2 fun v hv ↦ ?_
  have hBv : B v = -((L - B) v) := by simp [hv]
  have hle : ‖v‖ ≤ ‖(B.symm : E₃ →L[ℝ] E₃)‖ * ε * ‖v‖ := by
    calc ‖v‖ = ‖(B.symm : E₃ →L[ℝ] E₃) (B v)‖ := by simp
      _ ≤ ‖(B.symm : E₃ →L[ℝ] E₃)‖ * ‖B v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(B.symm : E₃ →L[ℝ] E₃)‖ * (ε * ‖v‖) := by
          gcongr
          rw [hBv, norm_neg]
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ = _ := by ring
  have : ‖v‖ = 0 := by
    by_contra h
    have hv0 : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    nlinarith
  exact norm_eq_zero.1 this

/-- **Straight lines to a linear ball.** Let `κ : E₃ → P` be an injective local diffeomorphism
with interior values, let `H` be a smooth map of `E₃` whose derivative stays `ε`-close to an
invertible `B` on a ball, with `ε` below the conorm of `B`, and let `ρ` be an injective local
diffeomorphism of `E₃` mapping `D₃` into that ball. Then every map of `D₃` on the straight line
from `κ ∘ H ∘ ρ` to `κ ∘ B ∘ ρ` is a smooth embedding. -/
theorem isSmoothEmbedding_straightLine [T2Space P] {κ : E₃ → P}
    (hκ : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, E₃) J ∞ κ z) (hκint : ∀ z, J.IsInteriorPoint (κ z))
    (hκinj : Injective κ) (B : E₃ ≃L[ℝ] E₃) {ε : NNReal}
    (hε : ε < ‖(B.symm : E₃ →L[ℝ] E₃)‖₊⁻¹) {δ : ℝ} {H : E₃ → E₃} (hH : ContDiff ℝ ∞ H)
    (hHB : ∀ z ∈ Metric.ball (0 : E₃) δ, ‖fderiv ℝ H z - B‖ ≤ ε) {ρ : E₃ → E₃}
    (hρ : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ∞ ρ z) (hρinj : Injective ρ)
    (hρδ : ∀ y : D₃, ρ y ∈ Metric.ball (0 : E₃) δ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsSmoothEmbedding (𝓡∂ 3) J ∞
      ((κ ∘ straightLine H (B : E₃ →L[ℝ] E₃) t ∘ ρ) ∘ (Subtype.val : D₃ → E₃)) := by
  set G := straightLine H (B : E₃ →L[ℝ] E₃) t
  have hGδ : ∀ z ∈ Metric.ball (0 : E₃) δ, ‖fderiv ℝ G z - B‖ ≤ ε := fun z hz ↦
    (norm_fderiv_straightLine_sub_le hH _ ht₀ ht₁ z).trans (hHB z hz)
  have hGs : ContDiff ℝ ∞ G := contDiff_straightLine hH _ t
  have hGloc : ∀ z ∈ Metric.ball (0 : E₃) δ, IsLocalDiffeomorphAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ∞ G z :=
    fun z hz ↦ isLocalDiffeomorphAt_of_injective_mfderiv hGs.contMDiff.contMDiffOn isOpen_univ
      (mem_univ z) BoundarylessManifold.isInteriorPoint (by simp)
      (by rw [mfderiv_eq_fderiv]; exact injective_of_norm_sub_le B hε (hGδ z hz)) rfl
  have happrox : ApproximatesLinearOn G (B : E₃ →L[ℝ] E₃) (Metric.ball (0 : E₃) δ) ε :=
    fun z₁ hz₁ z₂ hz₂ ↦ Convex.norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ ↦ (hGs.differentiable (by simp)) z) hGδ (convex_ball _ _) hz₂ hz₁
  refine isSmoothEmbedding_comp_val (fun y ↦ ?_) (fun y ↦ hκint _) ?_
  · exact IsLocalDiffeomorphAt.comp (hf := hρ y)
      (hg := IsLocalDiffeomorphAt.comp (hf := hGloc _ (hρδ y)) (hg := hκ _))
  · intro y₁ hy₁ y₂ hy₂ h
    have hG := happrox.injOn (Or.inr hε) (hρδ ⟨y₁, hy₁⟩) (hρδ ⟨y₂, hy₂⟩) (hκinj h)
    exact hρinj hG

end Composition

end ExoticS4.Annular
