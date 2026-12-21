/-
Pole charts preserving the actual framed spherical link (F l.582–586, 590–591).
-/
module

public import ExoticS4.Lib.Movie.LinkCharts
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic

/-!
# The actual framed link in a pole-free Euclidean chart

Reuse TauCeti's stereographic charts. The defining map is pulled back unchanged,
including its ordered normal coordinates. This constructs a chart presentation;
it does not assert a pole-change ambient isotopy, sweep invariance, a circle
parametrization, or a polygonal approximation. The ordered normal germ is preserved;
comparison of a chart's orientation with the standard Euclidean orientation is
not supplied here. See blueprint-movies.md §6.1.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Function TauCeti
open scoped Manifold ContDiff Topology RealInnerProductSpace

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- A specified pole outside the actual spherical carrier, not outside a surrogate
polygonal link. F l.590–591. -/
structure LinkPole (L : FramedLink) where
  /-- The specified point of the original unit sphere used as projection centre. -/
  point : sphere (0 : E4) 1
  /-- The entire original spherical link avoids this projection centre. -/
  avoids : (point : E4) ∉ linkSupport L

/-- Every supplied framed link has an admissible stereographic chart. -/
theorem nonempty_linkPole (L : FramedLink) : Nonempty (LinkPole L) := by
  obtain ⟨p, hp, h⟩ := exists_link_pole L
  exact ⟨⟨⟨p, hp⟩, h⟩⟩

namespace LinkPole

variable {L : FramedLink} (p : LinkPole L)

/-- Inverse stereographic projection, read in the original ambient four-space. -/
def lift (x : EuclideanSpace ℝ (Fin 3)) : E4 :=
  (stereographic' 3 p.point).symm x

/-- The actual link carrier in this Euclidean chart. -/
def support : Set (EuclideanSpace ℝ (Fin 3)) := p.lift ⁻¹' linkSupport L

/-- Pull back the supplied normal germ without modifying either normal coordinate. -/
def equation (x : EuclideanSpace ℝ (Fin 3)) : E2 := L.f (p.lift x)

/-- The inverse chart is smooth in the original ambient space. -/
theorem contDiff_lift : ContDiff ℝ ∞ p.lift :=
  contDiff_coe_comp_stereographic'_symm p.point

/-- No tangent direction is collapsed by inverse stereographic projection. -/
theorem injective_fderiv_lift (x : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ p.lift x) :=
  injective_fderiv_coe_comp_stereographic'_symm p.point x

/-- Every point of the inverse chart lies on the original unit sphere. -/
theorem norm_lift (x : EuclideanSpace ℝ (Fin 3)) : ‖p.lift x‖ = 1 := by
  exact norm_eq_of_mem_sphere ((stereographic' 3 p.point).symm x)

/-- Inverse stereographic projection identifies its tangent range with the tangent
hyperplane to the original sphere. This will preserve the rank-two normal germ. -/
theorem range_fderiv_lift (x : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.range (fderiv ℝ p.lift x).toLinearMap = (ℝ ∙ p.lift x)ᗮ := by
  have hz : (fun y : E4 => ‖y‖ ^ 2) ∘ p.lift = (fun _ => (1 : ℝ)) :=
    funext (fun y => by simp [p.norm_lift y])
  have hzero : (2 • innerSL ℝ (p.lift x)).comp (fderiv ℝ p.lift x) = 0 := by
    rw [← fderiv_norm_sq_apply, ← fderiv_comp x (hasStrictFDerivAt_norm_sq _).differentiableAt
      (p.contDiff_lift.differentiable (by simp) x), hz, fderiv_const_apply]
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simpa [mul_eq_zero] using congrArg (fun A => A v) hzero
  · simpa only [LinearMap.finrank_range_of_inj (p.injective_fderiv_lift x),
      finrank_euclideanSpace_fin] using
      (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 3) (v := p.lift x)
        (ne_zero_of_mem_unit_sphere ((stereographic' 3 p.point).symm x))).symm

/-- Chain rule for the unchanged ordered normal coordinates. -/
theorem hasFDerivAt_equation {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ p.support) :
    HasFDerivAt p.equation ((fderiv ℝ L.f (p.lift x)).comp (fderiv ℝ p.lift x)) x := by
  exact ((show ContDiffAt ℝ ∞ L.f (p.lift x) from
    (subset_of_mem_nhdsSet L.smooth) hx.1).differentiableAt (by simp)).hasFDerivAt.comp x
    (p.contDiff_lift.differentiable (by simp) x).hasFDerivAt

/-- The pulled-back normal germ is regular on the actual projected link.
The sphere tangent hyperplane, rather than all of four-space, suffices. -/
theorem surjective_fderiv_equation {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ p.support) : Surjective (fderiv ℝ p.equation x) := by
  intro a
  obtain ⟨v, hv⟩ := surjective_linkEquation_deriv L hx (a, 0)
  have horth : v ∈ (ℝ ∙ p.lift x)ᗮ := by
    simpa [Submodule.mem_orthogonal_singleton_iff_inner_right, mul_eq_zero] using
      congrArg Prod.snd hv
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp ((p.range_fderiv_lift x).symm ▸ horth)
  refine ⟨w, ?_⟩
  simpa only [(p.hasFDerivAt_equation hx).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_coe] using
    (congrArg (fderiv ℝ L.f (p.lift x)) hw).trans (congrArg Prod.fst hv)

/-- The supplied local smoothness survives pullback into three-space. -/
theorem contDiffAt_equation {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ p.support) :
    ContDiffAt ℝ ∞ p.equation x := by
  exact (show ContDiffAt ℝ ∞ L.f (p.lift x) from
    (subset_of_mem_nhdsSet L.smooth) hx.1).comp x p.contDiff_lift.contDiffAt

/-- Extraneous zeros away from the original defining germ remain excluded. -/
theorem exists_equation_open : ∃ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)),
    ∀ x, x ∈ p.support ↔ x ∈ U ∧ p.equation x = 0 := by
  obtain ⟨U, hU⟩ := exists_linkEquation_open L
  refine ⟨⟨p.lift ⁻¹' U, U.isOpen.preimage p.contDiff_lift.continuous⟩, ?_⟩
  exact fun x => by simpa [support, equation, linkEquation, p.norm_lift] using hU (p.lift x)

/-- A smooth regular-level atlas on the actual projected carrier. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (Fin 1 → ℝ) p.support :=
  regularLevelOnChartedSpace
    (fun x hx => (p.contDiffAt_equation hx).contMDiffAt.of_le (by simp))
    p.exists_equation_open.choose_spec
    (fun x hx => isRegularPoint_iff_surjective_fderiv.mpr (p.surjective_fderiv_equation hx))
    (by simp)

/-- The projected carrier is a smooth one-manifold. -/
theorem isManifold : letI := p.chartedSpace
    IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ p.support := by
  exact isManifold_regularLevelOn (m := ∞) (by simp)
    (fun x hx => (p.contDiffAt_equation hx).contMDiffAt)
    p.exists_equation_open.choose_spec
    (fun x hx => isRegularPoint_iff_surjective_fderiv.mpr (p.surjective_fderiv_equation hx))
    (by simp)

/-- Its actual inclusion into three-space is a smooth embedding. -/
theorem isSmoothEmbedding : letI := p.chartedSpace
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) (𝓡 3) ∞
      (Subtype.val : p.support → EuclideanSpace ℝ (Fin 3)) := by
  exact isSmoothEmbedding_coe_regularLevelOn (m := ∞) (by simp)
    (fun x hx => (p.contDiffAt_equation hx).contMDiffAt)
    p.exists_equation_open.choose_spec
    (fun x hx => isRegularPoint_iff_surjective_fderiv.mpr (p.surjective_fderiv_equation hx))
    (by simp)

/-- No original link point equals the chosen pole. -/
theorem coe_ne_point (x : linkSupport L) : (x : E4) ≠ p.point :=
  fun h => p.avoids (h ▸ x.property)

/-- The entire original link lies in this chart's source. -/
theorem mem_source (x : linkSupport L) :
    (⟨x, x.property.2⟩ : sphere (0 : E4) 1) ∈ (stereographic' 3 p.point).source := by
  simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff, ne_eq,
    Subtype.ext_iff] using p.coe_ne_point x

/-- The projection is defined on every original link point. -/
def project (x : linkSupport L) : EuclideanSpace ℝ (Fin 3) :=
  stereographic' 3 p.point ⟨x, x.property.2⟩

/-- Lifting the projected point recovers the original point exactly. -/
theorem lift_project (x : linkSupport L) : p.lift (p.project x) = x := by
  exact congrArg Subtype.val ((stereographic' 3 p.point).left_inv (p.mem_source x))

/-- Projecting a point lifted from the actual projected carrier recovers it. -/
theorem project_lift (x : p.support) : p.project ⟨p.lift x, x.property⟩ = x := by
  exact (stereographic' 3 p.point).right_inv (by simp)

/-- Projection is continuous on the entire compact original link. -/
theorem continuous_project : Continuous p.project := by
  exact (stereographic' 3 p.point).continuousOn.comp_continuous
    (continuous_subtypeVal.subtype_mk (fun x => x.property.2)) p.mem_source

/-- The actual projected and spherical carriers are explicitly homeomorphic. -/
def homeomorphSupport : p.support ≃ₜ linkSupport L where
  toFun x := ⟨p.lift x, x.property⟩
  invFun x := ⟨p.project x, show p.lift (p.project x) ∈ linkSupport L from
    (p.lift_project x).symm ▸ x.property⟩
  left_inv x := Subtype.ext (p.project_lift x)
  right_inv x := Subtype.ext (p.lift_project x)
  continuous_toFun := (p.contDiff_lift.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := p.continuous_project.subtype_mk _

/-- The projected link is compact; poles cannot create escaping strands. -/
instance compactSpace_support : CompactSpace p.support :=
  p.homeomorphSupport.symm.compactSpace

/-- Compactness of the actual subset of three-space. -/
theorem isCompact_support : IsCompact p.support :=
  isCompact_iff_compactSpace.mpr inferInstance

/-- The projected support is locally connected for its original subspace topology. -/
instance locallyConnectedSpace_support : LocallyConnectedSpace p.support :=
  p.homeomorphSupport.locallyConnectedSpace

/-- Chart transport preserves finiteness of the actual component set. -/
theorem finite_connectedComponents_support : Finite (ConnectedComponents p.support) := by
  infer_instance

/-- The actual partial change of stereographic coordinates. Its domain excludes
only the second pole; no global ambient isotopy is asserted. -/
def transition (q : LinkPole L) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  (stereographic' 3 p.point).symm.trans (stereographic' 3 q.point)

/-- Every projected link point lies in the change-of-chart domain. -/
theorem mem_transition_source (q : LinkPole L) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ p.support) : x ∈ (p.transition q).source := by
  exact ⟨by simp, q.mem_source ⟨p.lift x, hx⟩⟩

/-- Coordinate change lifts to exactly the same sphere point on its whole domain,
not just at link points. -/
theorem lift_transition (q : LinkPole L) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (p.transition q).source) : q.lift (p.transition q x) = p.lift x := by
  exact congrArg Subtype.val ((stereographic' 3 q.point).left_inv hx.2)

/-- The ordered normal defining maps agree throughout the overlap. -/
theorem equation_transition (q : LinkPole L) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (p.transition q).source) : q.equation (p.transition q x) = p.equation x :=
  congrArg L.f (p.lift_transition q hx)

/-- The coordinate change takes the actual link to the actual link. -/
theorem transition_mem_support (q : LinkPole L) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ p.support) : p.transition q x ∈ q.support := by
  exact (show q.lift (p.transition q x) ∈ linkSupport L from
    (p.lift_transition q (p.mem_transition_source q hx)).symm ▸ hx)

/-- Stereographic chart changes are smooth on their open domains. -/
theorem contDiffOn_transition (q : LinkPole L) :
    ContDiffOn ℝ ∞ (p.transition q) (p.transition q).source := by
  exact (contMDiffOn_of_mem_contDiffGroupoid
    (IsManifold.compatible_of_mem_maximalAtlas
      (stereographic'_mem_maximalAtlas p.point)
      (stereographic'_mem_maximalAtlas q.point))).contDiffOn

/-- Three admissible pole charts satisfy the cocycle identity on the entire link. -/
theorem transition_cocycle (q r : LinkPole L) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ p.support) :
    q.transition r (p.transition q x) = p.transition r x := by
  exact congrArg (stereographic' 3 r.point)
    (Subtype.ext (p.lift_transition q (p.mem_transition_source q hx)))

/-- Every link point has an open smooth change-of-chart neighbourhood. -/
theorem contDiffAt_transition (q : LinkPole L) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ p.support) : ContDiffAt ℝ ∞ (p.transition q) x :=
  (p.contDiffOn_transition q).contDiffAt
    ((p.transition q).open_source.mem_nhds (p.mem_transition_source q hx))

/-- The transition transports the full ordered framing differential, not just its
zero set or its rank. F l.590–591. -/
theorem fderiv_equation_transition (q : LinkPole L) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ p.support) :
    (fderiv ℝ q.equation (p.transition q x)).comp (fderiv ℝ (p.transition q) x) =
      fderiv ℝ p.equation x := by
  have heq : p.equation =ᶠ[nhds x] q.equation ∘ p.transition q :=
    Filter.Eventually.mono
      ((p.transition q).open_source.mem_nhds (p.mem_transition_source q hx))
      (fun y hy => (p.equation_transition q hy).symm)
  have hd := (q.hasFDerivAt_equation (p.transition_mem_support q hx)).comp x
    ((p.contDiffAt_transition q hx).differentiableAt (by simp)).hasFDerivAt
  simpa only [(q.hasFDerivAt_equation (p.transition_mem_support q hx)).fderiv] using
    (hd.congr_of_eventuallyEq heq).fderiv.symm

/-- Change of admissible pole chart on the actual carrier, retaining each sphere point. -/
def changeSupport (q : LinkPole L) : p.support ≃ₜ q.support :=
  p.homeomorphSupport.trans q.homeomorphSupport.symm

/-- The carrier homeomorphism is the actual stereographic coordinate change. -/
theorem coe_changeSupport (q : LinkPole L) (x : p.support) :
    (p.changeSupport q x : EuclideanSpace ℝ (Fin 3)) = p.transition q x := rfl

/-- The carrier comparison is smooth for the two actual regular-level atlases. -/
theorem contMDiff_changeSupport (q : LinkPole L) : letI := p.chartedSpace
    letI := q.chartedSpace
    ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞ (p.changeSupport q) := by
  let := p.chartedSpace
  let := q.chartedSpace
  refine contMDiffOn_univ.mp
    ((ContMDiffOn.iff_comp_isImmersion q.isSmoothEmbedding.isImmersion).mpr
      ⟨(p.changeSupport q).continuous.continuousOn, ?_⟩)
  exact (p.contDiffOn_transition q).contMDiffOn.comp
    p.isSmoothEmbedding.contMDiff.contMDiffOn
    (fun x _ => p.mem_transition_source q x.property)

/-- Two admissible poles give diffeomorphic actual link carriers, with the explicit
coordinate change above. This is a chart comparison, not an ambient isotopy or a
comparison of diagram/movie evaluations. -/
def diffeomorphSupport (q : LinkPole L) : letI := p.chartedSpace
    letI := q.chartedSpace
    p.support ≃ₘ⟮𝓘(ℝ, Fin 1 → ℝ), 𝓘(ℝ, Fin 1 → ℝ)⟯ q.support :=
  letI := p.chartedSpace
  letI := q.chartedSpace
  { toEquiv := (p.changeSupport q).toEquiv
    contMDiff_toFun := p.contMDiff_changeSupport q
    contMDiff_invFun := q.contMDiff_changeSupport p }

/-- The diffeomorphism keeps the exact ambient coordinate-change map. -/
theorem coe_diffeomorphSupport (q : LinkPole L) (x : p.support) :
    letI := p.chartedSpace
    letI := q.chartedSpace
    (p.diffeomorphSupport q x : EuclideanSpace ℝ (Fin 3)) = p.transition q x := rfl

end LinkPole

end ExoticS4.Movie
