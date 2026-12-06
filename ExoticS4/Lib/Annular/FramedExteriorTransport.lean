module

public import ExoticS4.Lib.Annular.FramedExterior
public import Mathlib.Topology.Homeomorph.Quotient
public import TauCeti.Geometry.Manifold.Diffeomorph.Tangent
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp

/-!
# Transport of framed exteriors

For the fibre comparison of F l.385–398, a diffeomorphism of complements
acts on the core and its two tangent representatives. The induced map on
normal quotients carries the framing and its prescribed collar classes.
-/

@[expose] public noncomputable section

open Set Function Manifold TauCeti Filter
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular

variable {H K M N N' V : Type*} [TopologicalSpace H] [TopologicalSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {I : ModelWithCorners ℝ ℝ H} {J : ModelWithCorners ℝ V K}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [TopologicalSpace N'] [ChartedSpace K N'] [IsManifold J ∞ N']
  (φ : N ≃ₘ⟮J, J⟯ N')

/-- F l.382, 392–393. The derivative carries the tangent line onto the
new tangent line, and so identifies the two normal quotients. -/
def curveNormalEquiv (f : M → N) (x : M) :
    (TangentSpace J (f x) ⧸ curveTangent I J f x) ≃ₗ[ℝ]
      (TangentSpace J (φ (f x)) ⧸ curveTangent I J (φ ∘ f) x) :=
  Submodule.Quotient.equiv _ _ (φ.mfderivToContinuousLinearEquiv (by simp) (f x)).toLinearEquiv
    (φ.range_mfderiv_diffeomorph_comp (by simp) f x).symm

omit [IsManifold I ∞ M] [FiniteDimensional ℝ V] [IsManifold J ∞ N] [IsManifold J ∞ N'] in
/-- A transported tangent representative has the transported normal class.
This also applies when the stored basepoint is given by a propositional equality. -/
theorem curveNormalEquiv_normalClass (f : M → N) (x : M) (v : TangentBundle J N)
    (hv : v.proj = f x) :
    curveNormalEquiv (I := I) φ f x (normalClass I f x v hv) =
      normalClass I (φ ∘ f) x (tangentMap J J φ v) (congrArg φ hv) := by
  obtain ⟨y, w⟩ := v
  change y = f x at hv
  subst y
  change (curveTangent I J (φ ∘ f) x).mkQ
    (φ.mfderivToContinuousLinearEquiv (by simp) (f x) w) = _
  rw [φ.mfderivToContinuousLinearEquiv_apply]
  rfl

/-- The smooth map on tangent representatives used for transport. -/
def exteriorTangentMap : C^∞⟮J.tangent, TangentBundle J N; J.tangent, TangentBundle J N'⟯ :=
  ⟨tangentMap J J φ, φ.contMDiff.contMDiff_tangentMap (by simp)⟩

/-- Apply one ambient diffeomorphism to the core and its tangent lifts. -/
def pushFramedCurve (f : FramedCurveMaps I J M N) : FramedCurveMaps I J M N' :=
  (φ.toContMDiffMap.comp f.1, fun j => (exteriorTangentMap φ).comp (f.2 j))

omit [FiniteDimensional ℝ V] in
/-- F l.319–324, 392–393. A fixed change of complement coordinates acts
continuously on the parametrized weak Whitney data. -/
theorem continuous_pushFramedCurve : Continuous (pushFramedCurve (I := I) (M := M) φ) :=
  ((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney _).comp continuous_fst).prodMk
    (continuous_pi fun j => (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney _).comp
      ((continuous_apply j).comp continuous_snd))

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
/-- F l.382, 392–393. Both transported classes form a basis of the new
normal quotient. -/
theorem IsFramedCurve.push {f : FramedCurveMaps I J M N} (hf : IsFramedCurve f) :
    IsFramedCurve (pushFramedCurve φ f) := by
  obtain ⟨he, h, hb⟩ := hf
  refine ⟨isSmoothEmbedding_diffeomorph_comp he φ,
    fun j x => congrArg φ (h j x), fun x => ?_⟩
  let A := curveNormalEquiv (I := I) φ f.1 x
  let v j := normalClass I f.1 x (f.2 j x) (h j x)
  have eqv (j : Fin 2) := curveNormalEquiv_normalClass (I := I) φ f.1 x (f.2 j x) (h j x)
  let w j := normalClass I (φ ∘ f.1) x (tangentMap J J φ (f.2 j x)) (congrArg φ (h j x))
  change LinearIndependent ℝ w ∧ Submodule.span ℝ (range w) = ⊤
  have hw : w = A.toLinearMap ∘ v := funext (fun j => (eqv j).symm)
  rw [hw]
  exact ⟨(hb x).1.map' A.toLinearMap A.ker,
    by rw [Set.range_comp, ← Submodule.map_span, show Submodule.span ℝ (range v) = ⊤ from
      (hb x).2, Submodule.map_top, LinearEquiv.range]⟩

variable {ι : Type*} {source : SourceCollars I M ι}
  {p : TargetCollars J N ι} {q : TargetCollars J N' ι}

/-- F l.319–324, 392–393. On a germ at each end the diffeomorphism carries
both the ray and the specified pair of tangent representatives. -/
def CarriesCollars (p : TargetCollars J N ι) (q : TargetCollars J N' ι) : Prop :=
  ∀ i, ∀ᶠ t : unitInterval in 𝓝 0,
    φ (p.ray i t) = q.ray i t ∧ ∀ j, tangentMap J J φ (p.frame i j t) = q.frame i j t

omit [FiniteDimensional ℝ V] in
theorem CarriesCollars.symm (h : CarriesCollars φ p q) : CarriesCollars φ.symm q p := by
  intro i
  filter_upwards [h i] with t ht
  refine ⟨by rw [← ht.1, φ.symm_apply_apply], fun j => ?_⟩
  rw [← ht.2 j]
  exact φ.tangentMap_symm_apply (by simp) _

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Equal tangent representatives determine the same normal class. -/
theorem normalClass_congr (f : M → N) (x : M) (v : TangentBundle J N)
    {w : TangentBundle J N} (h : v = w) (hv : v.proj = f x) (hw : w.proj = f x) :
    normalClass I f x v hv = normalClass I f x w hw := by
  subst w
  rfl

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
theorem MatchesCollars.push {f : FramedCurveMaps I J M N}
    (hf : MatchesCollars source p f) (h : CarriesCollars φ p q) :
    MatchesCollars source q (pushFramedCurve φ f) := by
  obtain ⟨base, ends⟩ := hf
  refine ⟨fun j x => congrArg φ (base j x), fun i => ?_⟩
  filter_upwards [ends i, h i] with t ht hg
  obtain ⟨he, hn⟩ := ht
  refine ⟨hg.1.symm.trans (congrArg φ he), fun j => ?_⟩
  let x := source.ray i t
  have eqn := congrArg (curveNormalEquiv (I := I) φ f.1 x) (hn j)
  rw [curveNormalEquiv_normalClass, curveNormalEquiv_normalClass] at eqn
  apply eqn.trans
  exact normalClass_congr _ _ _ (hg.2 j) _ _

variable {R S : Set N} {R' S' : Set N'}

/-- Push a parametrized tangle in a marked complement forward. -/
def pushExterior (h : CarriesCollars φ p q)
    (hr : ∀ x, φ x ∈ R' ↔ x ∈ R) (hs : ∀ x, φ x ∈ S' ↔ x ∈ S)
    (f : FramedExterior source p R S) : FramedExterior source q R' S' :=
  ⟨pushFramedCurve φ f.val, f.property.1.push φ,
    fun _ ⟨x, hx⟩ => hx ▸ (hr _).2 (f.property.2.1 ⟨x, rfl⟩),
    fun x => (hs _).trans (f.property.2.2.1 x), f.property.2.2.2.push φ h⟩

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
theorem pushFramedCurve_inverse (f : FramedCurveMaps I J M N) :
    pushFramedCurve φ.symm (pushFramedCurve φ f) = f := by
  apply Prod.ext
  · exact ContMDiffMap.ext (fun x => φ.symm_apply_apply (f.1 x))
  · exact funext fun j => ContMDiffMap.ext (fun x => φ.tangentMap_symm_apply (by simp) (f.2 j x))

/-- F l.392–393. A product-preserving diffeomorphism of complements induces
a homeomorphism on their spaces of parametrized framed tangles. -/
def framedExteriorHomeomorph (h : CarriesCollars φ p q)
    (hr : ∀ x, φ x ∈ R' ↔ x ∈ R) (hs : ∀ x, φ x ∈ S' ↔ x ∈ S) :
    FramedExterior source p R S ≃ₜ FramedExterior source q R' S' where
  toFun := pushExterior φ h hr hs
  invFun := pushExterior φ.symm (h.symm φ)
    (fun y => by simpa using (hr (φ.symm y)).symm)
    (fun y => by simpa using (hs (φ.symm y)).symm)
  left_inv f := Subtype.ext (pushFramedCurve_inverse φ f.val)
  right_inv f := Subtype.ext (pushFramedCurve_inverse φ.symm f.val)
  continuous_toFun := ((continuous_pushFramedCurve φ).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_pushFramedCurve φ.symm).comp continuous_subtypeVal).subtype_mk _

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
/-- A change of complement coordinates preserves the geometric relation,
including changes of tangent representatives by a tangent to the strand. -/
theorem SameGeometricExterior.push (h : CarriesCollars φ p q)
    (hr : ∀ x, φ x ∈ R' ↔ x ∈ R) (hs : ∀ x, φ x ∈ S' ↔ x ∈ S)
    {f g : FramedExterior source p R S} (hfg : SameGeometricExterior f g) :
    SameGeometricExterior (pushExterior φ h hr hs f) (pushExterior φ h hr hs g) := by
  obtain ⟨d, hd⟩ := hfg
  refine ⟨d, fun x => ?_⟩
  obtain ⟨he, hn⟩ := hd x
  refine ⟨congrArg φ he, fun j => ?_⟩
  have eqn := congrArg (curveNormalEquiv (I := I) φ f.val.1 x) (hn j)
  rw [curveNormalEquiv_normalClass, curveNormalEquiv_normalClass] at eqn
  exact eqn

/-- F l.392–393. The marked-complement homeomorphism descends to actual
geometric tangles with the quotient topology. -/
def geometricExteriorHomeomorph (h : CarriesCollars φ p q)
    (hr : ∀ x, φ x ∈ R' ↔ x ∈ R) (hs : ∀ x, φ x ∈ S' ↔ x ∈ S) :
    GeometricFramedExterior source p R S ≃ₜ GeometricFramedExterior source q R' S' := by
  let e := framedExteriorHomeomorph (source := source) φ h hr hs
  apply Homeomorph.Quot.congr e
  intro f g
  refine ⟨fun hfg => hfg.push φ h hr hs, fun hfg => ?_⟩
  have hback : SameGeometricExterior (e.symm (e f)) (e.symm (e g)) :=
    hfg.push φ.symm (h.symm φ)
      (fun y => by simpa using (hr (φ.symm y)).symm)
      (fun y => by simpa using (hs (φ.symm y)).symm)
  simpa using hback

end ExoticS4.Annular
