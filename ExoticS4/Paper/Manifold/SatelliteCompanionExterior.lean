/-
The smooth compact exterior of the actual torus-knot companion.
-/
import TauCeti.KnotTheory.TorusKnot
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.DefiningFunction
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic

/-!
# The geometric companion exterior

The companion in X l.956–963 is the embedded torus knot `T(2,p)` in the round
three-sphere. The normal-exponential tube provides an exterior as a compact
regular domain whose boundary is the image of the chosen normal sphere bundle.
The preferred longitude and the comparison with the companion group presentation
remain geometric certificates.
-/

open TauCeti Bundle Manifold Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar.Satellite

attribute [local instance] finrank_euclideanSpace_fin_succ_fact finrank_real_complex_fact'

/-- The round three-sphere carrying the companion knot. -/
noncomputable abbrev CompanionSphere := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private theorem isCoprime_two_odd (p : ℕ) (hp : Odd p) : IsCoprime (2 : ℤ) (p : ℤ) := by
  obtain ⟨m, hm⟩ := hp
  refine ⟨-(m : ℤ), 1, ?_⟩
  have hm' : (p : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  rw [hm']
  ring

/-- The actual smooth companion embedding `T(2,p)` in X l.956–963. -/
noncomputable def companionKnot (p : ℕ) (hp : Odd p) :
    TauCeti.SmoothCircleEmbedding (𝓡 3) CompanionSphere :=
  TauCeti.torusKnot 2 (p : ℤ) (isCoprime_two_odd p hp)

section Tube

variable (K : TauCeti.SmoothCircleEmbedding (𝓡 3) CompanionSphere)

private theorem smoothOrder_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

private abbrev NormalModel := EuclideanSpace ℝ (Fin 2)

private abbrev NormalFiber (z : Circle) :=
  K.isImmersion.NormalSpace z smoothOrder_ne_zero

/-- Each normal fibre of the companion knot is a real plane. -/
theorem finrank_normalFiber (z : Circle) : Module.finrank ℝ (NormalFiber K z) = 2 := by
  rw [K.isImmersion.finrank_normalSpace z smoothOrder_ne_zero, finrank_tangentSpace,
    finrank_tangentSpace]
  simp

private noncomputable instance normalRiemannian : RiemannianBundle (NormalFiber K) :=
  ⟨K.normalRiemannianMetric smoothOrder_ne_zero⟩

set_option synthInstance.maxHeartbeats 100000 in
-- The dependent normal-fibre norm uses the induced Riemannian bundle instance.
/-- A normal-exponential tube and its compatible regular equation in the sphere. -/
structure NormalCompanionTube where
  /-- Pointwise radius of the chosen closed normal discs. -/
  radius : C^∞⟮𝓡 1, Circle; 𝓘(ℝ), ℝ⟯
  radius_pos : ∀ z, 0 < radius z
  /-- A global regular equation, negative on the interior of the tube. -/
  equation : C^∞⟮𝓡 3, CompanionSphere; 𝓘(ℝ), ℝ⟯
  regular : IsRegularValue (𝓡 3) 𝓘(ℝ) equation 0
  neg_eq : {x | equation x < 0} =
    K.normalExp smoothOrder_ne_zero '' {v : TotalSpace NormalModel (NormalFiber K) |
      ‖v.snd‖ < radius v.proj}
  nonpos_eq : {x | equation x ≤ 0} =
    K.normalExp smoothOrder_ne_zero '' {v : TotalSpace NormalModel (NormalFiber K) |
      ‖v.snd‖ ≤ radius v.proj}
  zero_eq : {x | equation x = 0} =
    K.normalExp smoothOrder_ne_zero '' {v : TotalSpace NormalModel (NormalFiber K) |
      ‖v.snd‖ = radius v.proj}
  disc_embedding :
    IsClosedEmbedding ({v : TotalSpace NormalModel (NormalFiber K) |
      ‖v.snd‖ ≤ radius v.proj}.domRestrict (K.normalExp smoothOrder_ne_zero))
  sphere_embedding :
    IsClosedEmbedding ({v : TotalSpace NormalModel (NormalFiber K) |
      ‖v.snd‖ = radius v.proj}.domRestrict (K.normalExp smoothOrder_ne_zero))

private theorem nonempty_tube : Nonempty (NormalCompanionTube K) := by
  have hc : IsClosed (range K) := (isCompact_range K.contMDiff.continuous).isClosed
  have hdim : Module.finrank ℝ NormalModel =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) -
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp
  obtain ⟨r, f, hr, -, hreg, -, -, -, hd, hs, -, hle, hlt, heq⟩ :=
    K.exists_regular_definingFunction_normalExp hc hdim (O := univ) isOpen_univ
      (subset_univ _) (ε := fun _ ↦ 1) continuous_const (fun _ ↦ one_pos)
  exact ⟨⟨r, hr, f, hreg, hlt, hle, heq, hd, hs⟩⟩

/-- Choose a normal tube for the companion from the tubular neighborhood theorem. -/
noncomputable def companionTube : NormalCompanionTube K :=
  Classical.choice (nonempty_tube K)

namespace NormalCompanionTube

/-- The coordinate orientation of the four-dimensional ambient Euclidean space. -/
noncomputable abbrev ambientOrientation := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation

variable {K} (T : NormalCompanionTube K)

/-- The knot is in the interior of the chosen tube. -/
theorem equation_knot_neg (z : Circle) : T.equation (K z) < 0 := by
  change K z ∈ {x | T.equation x < 0}
  rw [T.neg_eq]
  refine ⟨zeroSection NormalModel (NormalFiber K) z, ?_, K.normalExp_zeroSection _ z⟩
  change ‖(0 : NormalFiber K z)‖ < T.radius z
  simpa using T.radius_pos z

/-- The compact companion exterior, the closed complement of the open tube. -/
abbrev Exterior := {x : CompanionSphere // -T.equation x ≤ 0}

private theorem exterior_regular :
    IsRegularValue (𝓡 3) 𝓘(ℝ) (fun x ↦ -T.equation x) 0 := by
  change IsRegularValue (𝓡 3) 𝓘(ℝ) (-(T.equation : CompanionSphere → ℝ)) 0
  rw [TauCeti.isRegularValue_neg_iff, neg_zero]
  exact T.regular

private theorem companion_dim :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := by simp

instance : CompactSpace T.Exterior :=
  isCompact_iff_compactSpace.mp
    (isClosed_le T.equation.contMDiff.continuous.neg continuous_const).isCompact

noncomputable instance : ChartedSpace (EuclideanHalfSpace 3) T.Exterior :=
  TauCeti.scalarRegularSublevelChartedSpace (T.equation.contMDiff.neg.of_le (by simp))
    T.exterior_regular companion_dim

instance : IsManifold (𝓡∂ 3) ∞ T.Exterior :=
  TauCeti.isManifold_scalarRegularSublevel T.exterior_regular companion_dim (by simp)
    T.equation.contMDiff.neg

/-- The open companion exterior, the complement of the entire closed normal tube. -/
noncomputable def openExterior : Opens CompanionSphere :=
  ⟨{x | 0 < T.equation x}, isOpen_lt continuous_const T.equation.contMDiff.continuous⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- The open exterior omits precisely the image of the closed normal discs. -/
theorem openExterior_eq_compl :
    (T.openExterior : Set CompanionSphere) =
      (K.normalExp smoothOrder_ne_zero '' {v : TotalSpace NormalModel (NormalFiber K) |
        ‖v.snd‖ ≤ T.radius v.proj})ᶜ := by
  rw [← T.nonpos_eq]
  ext x
  change (0 < T.equation x) ↔ ¬ T.equation x ≤ 0
  exact lt_iff_not_ge

/-- The manifold boundary of the companion exterior is the normal-sphere level. -/
theorem exterior_boundary :
    (𝓡∂ 3).boundary T.Exterior = {x : T.Exterior | T.equation x = 0} := by
  have hb := TauCeti.boundary_scalarRegularSublevel T.exterior_regular companion_dim (by simp)
    T.equation.contMDiff.neg
  ext x
  have hx := Set.ext_iff.mp hb x
  exact hx.trans neg_eq_zero

/-- The boundary points in the ambient sphere are precisely the image of the normal circles. -/
theorem exterior_boundary_image :
    (Subtype.val : T.Exterior → CompanionSphere) '' (𝓡∂ 3).boundary T.Exterior =
      K.normalExp smoothOrder_ne_zero '' {v : TotalSpace NormalModel (NormalFiber K) |
        ‖v.snd‖ = T.radius v.proj} := by
  rw [T.exterior_boundary, ← T.zero_eq]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, by rw [show T.equation x = 0 from hx, neg_zero]⟩,
      hx, rfl⟩

private noncomputable instance normalFiberBundle : FiberBundle NormalModel (NormalFiber K) :=
  K.normalSpaceFiberBundle smoothOrder_ne_zero (by simp [NormalModel])

private abbrev TubeSphere :=
  {v : TotalSpace NormalModel (NormalFiber K) // ‖v.snd‖ = T.radius v.proj}

private noncomputable def meridianPoint (z : Circle) (u : sphere (0 : NormalFiber K z) 1) :
    T.TubeSphere :=
  ⟨⟨z, T.radius z • (u : NormalFiber K z)⟩, by
    change ‖T.radius z • (u : NormalFiber K z)‖ = T.radius z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (T.radius_pos z),
      mem_sphere_zero_iff_norm.mp u.property, mul_one]⟩

private theorem meridianPoint_continuous (z : Circle) : Continuous (T.meridianPoint z) := by
  apply Continuous.subtype_mk
  have h := (continuous_subtypeVal : Continuous
    (Subtype.val : sphere (0 : NormalFiber K z) 1 → NormalFiber K z)).const_smul (T.radius z)
  exact (FiberBundle.continuous_totalSpaceMk NormalModel (NormalFiber K) z).comp h

private theorem meridianPoint_image_mem (z : Circle) (u : sphere (0 : NormalFiber K z) 1) :
    K.normalExp smoothOrder_ne_zero (T.meridianPoint z u).val ∈ {x | T.equation x = 0} := by
  rw [T.zero_eq]
  exact ⟨(T.meridianPoint z u).val, (T.meridianPoint z u).property, rfl⟩

/-- The closed normal two-dimensional fibre supplies its actual meridian in the exterior.
The domain is the unit circle of that fibre, without a choice of its angular coordinate. -/
noncomputable def meridianCircle (z : Circle) : C(sphere (0 : NormalFiber K z) 1, T.Exterior) :=
  let f : C(sphere (0 : NormalFiber K z) 1, CompanionSphere) :=
    ⟨fun u ↦ K.normalExp smoothOrder_ne_zero (T.meridianPoint z u).val,
      T.sphere_embedding.continuous.comp (T.meridianPoint_continuous z)⟩
  f.codRestrict {x : CompanionSphere | -T.equation x ≤ 0} fun u ↦
    neg_nonpos.mpr (show T.equation (f u) = 0 from T.meridianPoint_image_mem z u).ge

/-- The meridian is embedded in the compact exterior. -/
theorem isEmbedding_meridianCircle (z : Circle) : IsEmbedding (T.meridianCircle z) := by
  let : CompactSpace (sphere (0 : NormalFiber K z) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  apply ((T.meridianCircle z).continuous.isClosedEmbedding ?_).isEmbedding
  intro u v h
  apply Subtype.ext
  have heq : K.normalExp smoothOrder_ne_zero (T.meridianPoint z u).val =
      K.normalExp smoothOrder_ne_zero (T.meridianPoint z v).val :=
    congrArg (Subtype.val : T.Exterior → CompanionSphere) h
  have h' : T.meridianPoint z u = T.meridianPoint z v := by
    apply T.sphere_embedding.injective
    exact heq
  have h'' : T.radius z • (u : NormalFiber K z) = T.radius z • (v : NormalFiber K z) :=
    TotalSpace.mk_injective z (congrArg (Subtype.val : T.TubeSphere → _) h')
  exact (smul_right_injective _ (T.radius_pos z).ne') h''

/-- The meridian lies on the boundary of the exterior. -/
theorem meridianCircle_mem_boundary (z : Circle) (u : sphere (0 : NormalFiber K z) 1) :
    T.meridianCircle z u ∈ (𝓡∂ 3).boundary T.Exterior := by
  rw [T.exterior_boundary]
  exact T.meridianPoint_image_mem z u

end NormalCompanionTube
end Tube

/-- The compact exterior used on the companion side of the satellite construction. -/
noncomputable abbrev torusCompanionExterior (p : ℕ) (hp : Odd p) :=
  (companionTube (companionKnot p hp)).Exterior

end ExoticS4.KnotBar.Satellite
