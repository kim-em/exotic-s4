/- Finite smooth circle presentations of the actual spherical link, F l.1189–1195, 1272–1306. -/
module

public import ExoticS4.Lib.Movie.LinkCircles
public import ExoticS4.Lib.Movie.LinkPole
public import TauCeti.KnotTheory.SmoothLink.Basic

/-!
# Finite smooth circle presentations of spherical links

The component circles parametrize the actual carrier of a `FramedLink`.
They use its regular-level orientation and retain its ordered normal equation.
This is geometric input for diagram realization, not a proof of the signed
movie functoriality used at F l.1189–1195 and 1272–1306.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function TauCeti
open scoped Manifold ContDiff Topology

namespace SphericalLinkCircles

variable (L : FramedLink)

/-- The number of connected components of the actual spherical link.
(F l.582–586). -/
def count : ℕ := Nat.card (ConnectedComponents (linkSupport L))

/-- Enumerate actual connected components, allowing the empty link.
(F l.582–586). -/
def componentClass : Fin (count L) ≃ ConnectedComponents (linkSupport L) :=
  (Finite.equivFin _).symm

/-- A point on the specified actual component. (F l.582–586). -/
def componentPoint (i : Fin (count L)) : linkSupport L :=
  Quotient.out (componentClass L i)

/-- The selected point belongs to the specified component class.
(F l.582–586). -/
theorem componentPoint_class (i : Fin (count L)) :
    ConnectedComponents.mk (componentPoint L i) = componentClass L i :=
  Quotient.out_eq _

/-- Use the original component's open-submanifold atlas. (F l.582–586). -/
local instance (i : Fin (count L)) :
    ChartedSpace (Fin 1 → ℝ) (linkComponent L (componentPoint L i)) :=
  linkComponentChartedSpace L (componentPoint L i)

/-- Each actual component is a smooth one-manifold. (F l.582–586). -/
local instance (i : Fin (count L)) :
    IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (linkComponent L (componentPoint L i)) :=
  isManifold_linkComponent L (componentPoint L i)

/-- A positively oriented parametrization of the original component, with basepoint fixed.
(F l.582–586). -/
def parametrization (i : Fin (count L)) :
    Circle ≃ₘ^∞⟮𝓡 1, 𝓘(ℝ, Fin 1 → ℝ)⟯ linkComponent L (componentPoint L i) :=
  (exists_circleParametrization L (componentPoint L i)).choose

/-- The component parameter starts at the chosen original point.
(F l.582–586). -/
theorem parametrization_one (i : Fin (count L)) :
    parametrization L i 1 = ⟨componentPoint L i, mem_connectedComponent⟩ :=
  (exists_circleParametrization L (componentPoint L i)).choose_spec.1

/-- The component parameter has the original regular-level orientation.
(F l.582–586). -/
theorem parametrization_orientation (i : Fin (count L)) (z : Circle) :
    Manifold.Orientation.IsOrientationPreservingAt circleOrientation
      (linkComponentOrientation L (componentPoint L i)) (parametrization L i) z :=
  (exists_circleParametrization L (componentPoint L i)).choose_spec.2 z

/-- The original four-dimensional point on a parameter circle. (F l.582–586). -/
def spherical (i : Fin (count L)) (z : Circle) : E4 :=
  linkComponentInclusion L (componentPoint L i) (parametrization L i z)

/-- Each point remains on its own original connected component.
(F l.582–586). -/
theorem spherical_component (i : Fin (count L)) (z : Circle) :
    (parametrization L i z : linkSupport L) ∈ connectedComponent (componentPoint L i) :=
  (parametrization L i z).property

/-- The spherical parametrization does not change the carrier. (F l.582–586). -/
theorem spherical_mem (i : Fin (count L)) (z : Circle) :
    spherical L i z ∈ linkSupport L :=
  (parametrization L i z).val.property

/-- The parametrized point belongs to precisely the enumerated component.
(F l.582–586). -/
theorem spherical_class (i : Fin (count L)) (z : Circle) :
    ConnectedComponents.mk (parametrization L i z : linkSupport L) = componentClass L i :=
  (ConnectedComponents.coe_eq_coe'.mpr (spherical_component L i z)).trans
    (componentPoint_class L i)

/-- Distinct original components cannot share a parametrized point.
(F l.582–586). -/
theorem index_eq_of_spherical_eq {i j : Fin (count L)} {z w : Circle}
    (h : spherical L i z = spherical L j w) : i = j :=
  (componentClass L).injective ((spherical_class L i z).symm.trans
    ((congrArg ConnectedComponents.mk
      (show (parametrization L i z : linkSupport L) = parametrization L j w from
        Subtype.ext h)).trans (spherical_class L j w)))

/-- The two component and circle parameters are determined by the original point.
(F l.582–586). -/
theorem injective_spherical : Injective (fun x : Fin (count L) × Circle =>
    spherical L x.1 x.2) := by
  rintro ⟨i, z⟩ ⟨j, w⟩ h
  cases index_eq_of_spherical_eq L h
  exact Prod.ext rfl ((parametrization L i).injective (Subtype.ext (Subtype.ext h)))

/-- The finite component index of an original point. (F l.582–586). -/
def index (x : linkSupport L) : Fin (count L) :=
  (componentClass L).symm (ConnectedComponents.mk x)

/-- Component enumeration recovers the component of every original point.
(F l.582–586). -/
theorem mem_component_index (x : linkSupport L) :
    x ∈ connectedComponent (componentPoint L (index L x)) :=
  ConnectedComponents.coe_eq_coe'.mp
    ((componentPoint_class L (index L x)).trans
      ((componentClass L).apply_symm_apply (ConnectedComponents.mk x))).symm

/-- Every original point occurs on one of the finite parameter circles.
(F l.582–586). -/
theorem spherical_surjective (x : linkSupport L) :
    ∃ i z, spherical L i z = x :=
  ⟨index L x, (parametrization L (index L x)).symm ⟨x, mem_component_index L x⟩,
    congrArg (linkComponentInclusion L (componentPoint L (index L x)))
      ((parametrization L (index L x)).apply_symm_apply _)⟩

/-- Each original component circle is smoothly embedded in the original ambient space.
(F l.582–586). -/
theorem isSmoothEmbedding_spherical (i : Fin (count L)) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 4) ∞ (spherical L i) := by
  refine ⟨((isSmoothEmbedding_linkComponent L (componentPoint L i)).contMDiff.comp
    (parametrization L i).contMDiff).isImmersion_of_injective_mfderiv (by simp) ?_,
    (isSmoothEmbedding_linkComponent L (componentPoint L i)).isEmbedding.comp
      (parametrization L i).toHomeomorph.isEmbedding⟩
  intro z
  rw [mfderiv_comp z
    ((isSmoothEmbedding_linkComponent L (componentPoint L i)).contMDiff.mdifferentiableAt
      (by simp)) ((parametrization L i).mdifferentiable (by simp) z),
    ContinuousLinearMap.coe_comp, ← (parametrization L i).mfderivToContinuousLinearEquiv_coe
      (by simp)]
  exact ((isSmoothEmbedding_linkComponent L (componentPoint L i)).isImmersion.mfderiv_injective
    (by simp) _).comp ((parametrization L i).mfderivToContinuousLinearEquiv (by simp) z).injective

/-- The actual spherical link as a finite family of embedded smooth circles.
(F l.582–586). -/
def smoothLink : SmoothLinkEmbedding (𝓡 4) E4 (count L) where
  component i := SmoothEmbedding.ofIsSmoothEmbedding (spherical L i)
    (isSmoothEmbedding_spherical L i)
  pairwiseDisjoint_range := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ ⟨z, hz⟩ ⟨w, hw⟩ =>
      hij (index_eq_of_spherical_eq L (by
        simpa only [SmoothEmbedding.ofIsSmoothEmbedding_apply] using hz.trans hw.symm))

/-- The bundled smooth link uses the original parametrization pointwise.
(F l.582–586). -/
@[simp] theorem smoothLink_apply (i : Fin (count L)) (z : Circle) :
    smoothLink L i z = spherical L i z :=
  SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ _

/-- The finite smooth link has exactly the entire original spherical carrier as its range.
(F l.582–586). -/
theorem range_smoothLink : (smoothLink L).range = linkSupport L := by
  ext x
  simp only [SmoothLinkEmbedding.mem_range_iff, smoothLink_apply]
  exact ⟨fun ⟨i, z, h⟩ => h ▸ spherical_mem L i z,
    fun hx => spherical_surjective L ⟨x, hx⟩⟩

/-- The entire finite circle family varies continuously in its original spherical carrier.
(F l.582–586). -/
theorem continuous_spherical : Continuous (fun x : Fin (count L) × Circle =>
    spherical L x.1 x.2) :=
  continuous_prod_of_discrete_left.mpr fun i =>
    (isSmoothEmbedding_spherical L i).contMDiff.continuous

/-- The total circle map has exactly the original carrier as range.
(F l.582–586). -/
theorem range_spherical : Set.range (fun x : Fin (count L) × Circle =>
    spherical L x.1 x.2) = linkSupport L := by
  ext x
  exact ⟨fun ⟨⟨i, z⟩, h⟩ => h ▸ spherical_mem L i z,
    fun hx => (spherical_surjective L ⟨x, hx⟩).elim fun i hi =>
      hi.elim fun z hz => ⟨(i, z), hz⟩⟩

/-- The actual spherical carrier is homeomorphic to the entire finite union of circles.
Its composite with the carrier inclusion is the original ambient parametrization. (F l.582–586). -/
def homeomorphSupport : (Fin (count L) × Circle) ≃ₜ linkSupport L :=
  (((continuous_spherical L).isClosedEmbedding
    (injective_spherical L)).isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr (range_spherical L))

/-- The carrier homeomorphism retains each original ambient parameter point.
(F l.582–586). -/
@[simp] theorem coe_homeomorphSupport (x : Fin (count L) × Circle) :
    (homeomorphSupport L x : E4) = spherical L x.1 x.2 :=
  rfl

/-- The original link's regular-level atlas, before any choice of projection.
(F l.582–586). -/
local instance : ChartedSpace (Fin 1 → ℝ) (linkSupport L) := framedLinkChartedSpace L

/-- The entire original carrier is a smooth one-manifold. (F l.582–586). -/
local instance : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (linkSupport L) := isManifold_framedLink L

/-- A parameter circle regarded as a map into the entire original carrier.
(F l.582–586). -/
def onSupport (i : Fin (count L)) (z : Circle) : linkSupport L :=
  parametrization L i z

/-- The circle maps are smooth into the original regular-level carrier.
(F l.582–586). -/
theorem contMDiff_onSupport (i : Fin (count L)) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) ∞ (onSupport L i) :=
  (isSmoothEmbedding_framedLink L).contMDiff_iff_comp.mpr
    (isSmoothEmbedding_spherical L i).contMDiff

/-- The ambient sphere has dimension three. (F l.582–586). -/
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- Stereographic projection is smooth on the whole original link.
(F l.582–586). -/
theorem contMDiff_project (p : LinkPole L) :
    ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 3) ∞ p.project := by
  exact (contMDiffOn_of_mem_maximalAtlas (stereographic'_mem_maximalAtlas p.point)).comp_contMDiff
    ((isSmoothEmbedding_framedLink L).contMDiff.codRestrict_sphere (fun x => x.property.2))
    p.mem_source

/-- The same finite circle family, in the specified admissible pole chart.
(F l.582–586). -/
def projected (p : LinkPole L) (i : Fin (count L)) (z : Circle) :
    EuclideanSpace ℝ (Fin 3) :=
  p.project (onSupport L i z)

/-- All projected circles are smooth, with the actual original carrier as source.
(F l.582–586). -/
theorem contMDiff_projected (p : LinkPole L) (i : Fin (count L)) :
    ContMDiff (𝓡 1) (𝓡 3) ∞ (projected L p i) :=
  (contMDiff_project L p).comp (contMDiff_onSupport L i)

/-- A projected point lifts to precisely its original point. (F l.582–586). -/
theorem lift_projected (p : LinkPole L) (i : Fin (count L)) (z : Circle) :
    p.lift (projected L p i z) = spherical L i z :=
  p.lift_project (onSupport L i z)

/-- Inverse stereographic projection recovers the original component circle exactly.
(F l.582–586). -/
theorem lift_comp_projected (p : LinkPole L) (i : Fin (count L)) :
    p.lift ∘ projected L p i = spherical L i :=
  funext (lift_projected L p i)

/-- The projected circles remain injective. (F l.582–586). -/
theorem injective_projected (p : LinkPole L) (i : Fin (count L)) :
    Injective (projected L p i) :=
  (show Injective (p.lift ∘ projected L p i) from
    (lift_comp_projected L p i).symm ▸
      (isSmoothEmbedding_spherical L i).isEmbedding.injective).of_comp

/-- The actual component circle is smoothly embedded in three-space in every pole chart.
(F l.582–586). -/
theorem isSmoothEmbedding_projected (p : LinkPole L) (i : Fin (count L)) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (projected L p i) :=
  ⟨(contMDiff_projected L p i).isImmersion_of_isImmersion_comp (g := p.lift) (by simp)
    (fun _ => p.contDiff_lift.contMDiff.mdifferentiableAt (by simp))
    ((lift_comp_projected L p i).symm ▸ (isSmoothEmbedding_spherical L i).isImmersion),
    ((contMDiff_projected L p i).continuous.isClosedEmbedding
      (injective_projected L p i)).isEmbedding⟩

/-- Projection preserves the distinction between the original connected components.
(F l.582–586). -/
theorem index_eq_of_projected_eq (p : LinkPole L) {i j : Fin (count L)} {z w : Circle}
    (h : projected L p i z = projected L p j w) : i = j :=
  index_eq_of_spherical_eq L ((congrFun (lift_comp_projected L p i) z).symm.trans
    ((congrArg p.lift h).trans (congrFun (lift_comp_projected L p j) w)))

/-- A finite smooth link in three-space with the actual stereographic carrier.
(F l.582–586). -/
def poleSmoothLink (p : LinkPole L) : SmoothLinkEmbedding (𝓡 3)
    (EuclideanSpace ℝ (Fin 3)) (count L) where
  component i := SmoothEmbedding.ofIsSmoothEmbedding (projected L p i)
    (isSmoothEmbedding_projected L p i)
  pairwiseDisjoint_range := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ ⟨z, hz⟩ ⟨w, hw⟩ =>
      hij (index_eq_of_projected_eq L p (by
        simpa only [SmoothEmbedding.ofIsSmoothEmbedding_apply] using hz.trans hw.symm))

/-- The bundled link uses the specified pole chart pointwise. (F l.582–586). -/
@[simp] theorem poleSmoothLink_apply (p : LinkPole L) (i : Fin (count L)) (z : Circle) :
    poleSmoothLink L p i z = projected L p i z :=
  SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ _

/-- Every projected component belongs to the original projected carrier.
(F l.582–586). -/
theorem projected_mem (p : LinkPole L) (i : Fin (count L)) (z : Circle) :
    projected L p i z ∈ p.support :=
  show p.lift (projected L p i z) ∈ linkSupport L from
    (lift_projected L p i z).symm ▸ spherical_mem L i z

/-- All points of the actual projected carrier occur on the finite circle family.
(F l.582–586). -/
theorem projected_surjective (p : LinkPole L) (x : p.support) :
    ∃ i z, projected L p i z = x := by
  obtain ⟨i, z, h⟩ := spherical_surjective L ⟨p.lift x, x.property⟩
  exact ⟨i, z, (congrArg p.project (show onSupport L i z = ⟨p.lift x, x.property⟩ from
    Subtype.ext h)).trans (p.project_lift x)⟩

/-- The finite projected smooth link occupies exactly the actual pole-chart carrier.
(F l.582–586). -/
theorem range_poleSmoothLink (p : LinkPole L) : (poleSmoothLink L p).range = p.support := by
  ext x
  simp only [SmoothLinkEmbedding.mem_range_iff, poleSmoothLink_apply]
  exact ⟨fun ⟨i, z, h⟩ => h ▸ projected_mem L p i z,
    fun hx => projected_surjective L p ⟨x, hx⟩⟩

/-- Changing the pole chart preserves every original circle parameter point.
(F l.582–586). -/
theorem transition_projected (p q : LinkPole L) (i : Fin (count L)) (z : Circle) :
    p.transition q (projected L p i z) = projected L q i z :=
  congrArg (stereographic' 3 q.point) (Subtype.ext (lift_projected L p i z))

/-- The full ordered normal differential on each projected circle is the pullback
of the original defining germ, as required at F l.1272–1283. -/
theorem framingDerivative_projected (p : LinkPole L) (i : Fin (count L)) (z : Circle) :
    fderiv ℝ p.equation (projected L p i z) =
      (fderiv ℝ L.f (spherical L i z)).comp (fderiv ℝ p.lift (projected L p i z)) := by
  simpa only [lift_projected] using (p.hasFDerivAt_equation (projected_mem L p i z)).fderiv

/-- Both original normal directions remain independent in the pole chart.
(F l.590–598, 1272–1283). -/
theorem surjective_framingDerivative (p : LinkPole L) (i : Fin (count L)) (z : Circle) :
    Surjective (fderiv ℝ p.equation (projected L p i z)) :=
  p.surjective_fderiv_equation (projected_mem L p i z)

/-- Pole change preserves both ordered framing covectors on the finite family,
not just the carrier or its tangent line (F l.1189–1190, 1272–1283). -/
theorem framingDerivative_transition (p q : LinkPole L) (i : Fin (count L)) (z : Circle) :
    (fderiv ℝ q.equation (projected L q i z)).comp
      (fderiv ℝ (p.transition q) (projected L p i z)) =
        fderiv ℝ p.equation (projected L p i z) := by
  simpa only [transition_projected] using
    p.fderiv_equation_transition q (projected_mem L p i z)

/-- The original ordered normal equation vanishes identically along each projected circle.
(F l.590–598, 1272–1283). -/
theorem equation_comp_projected (p : LinkPole L) (i : Fin (count L)) :
    p.equation ∘ projected L p i = fun _ => 0 :=
  funext fun z => (congrArg L.f (lift_projected L p i z)).trans
    (L.f_eq_zero _ (spherical_mem L i z).1)

/-- The normal differential annihilates the actual parametrized tangent line.
(F l.590–598, 1272–1283). -/
theorem framingDerivative_comp_tangent (p : LinkPole L) (i : Fin (count L)) (z : Circle) :
    (mfderiv (𝓡 3) 𝓘(ℝ, E2) p.equation (projected L p i z)).comp
      (mfderiv (𝓡 1) (𝓡 3) (projected L p i) z) = 0 := by
  have hd := mfderiv_comp z
    ((p.contDiffAt_equation (projected_mem L p i z)).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_projected L p i).mdifferentiableAt (by simp))
  rw [equation_comp_projected L p i, mfderiv_const] at hd
  exact hd.symm

/-- The same full-rank normal coframe, written as a manifold derivative.
(F l.590–598, 1272–1283). -/
theorem surjective_normal_mfderiv (p : LinkPole L) (i : Fin (count L)) (z : Circle) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, E2) p.equation (projected L p i z)) :=
  isRegularPoint_iff.mp (isRegularPoint_iff_surjective_fderiv.mpr
    (surjective_framingDerivative L p i z))

/-- The kernel of the original normal coframe is one-dimensional in the pole chart.
(F l.590–598, 1272–1283). -/
theorem finrank_framingKernel (p : LinkPole L) (i : Fin (count L)) (z : Circle) :
    Module.finrank ℝ (LinearMap.ker
      (mfderiv (𝓡 3) 𝓘(ℝ, E2) p.equation (projected L p i z)).toLinearMap) = 1 := by
  have hd := (mfderiv (𝓡 3) 𝓘(ℝ, E2) p.equation
    (projected L p i z)).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surjective_normal_mfderiv L p i z), finrank_top,
    finrank_tangentSpace, finrank_tangentSpace] at hd
  simp only [finrank_euclideanSpace_fin] at hd
  omega

/-- The actual tangent line is exactly the kernel of the retained ordered normal coframe.
(F l.590–598, 1272–1283). -/
theorem tangentRange_eq_framingKernel (p : LinkPole L) (i : Fin (count L)) (z : Circle) :
    (mfderiv (𝓡 1) (𝓡 3) (projected L p i) z).toLinearMap.range =
      (mfderiv (𝓡 3) 𝓘(ℝ, E2) p.equation (projected L p i z)).toLinearMap.ker := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · exact LinearMap.range_le_ker_iff.mpr (congrArg ContinuousLinearMap.toLinearMap
      (framingDerivative_comp_tangent L p i z))
  · rw [LinearMap.finrank_range_of_inj
      ((isSmoothEmbedding_projected L p i).isImmersion.mfderiv_injective (by simp) z),
      finrank_tangentSpace, finrank_euclideanSpace_fin, finrank_framingKernel]

/-- Every actual spherical link admits a finite smooth link presentation with its exact
carrier, without an extra finite-component or orientation hypothesis (F l.1189–1195). -/
theorem exists_smoothLink : ∃ n, ∃ K : SmoothLinkEmbedding (𝓡 4) E4 n,
    K.range = linkSupport L :=
  ⟨count L, smoothLink L, range_smoothLink L⟩

/-- Every admissible pole gives a finite smooth presentation of the actual projected carrier.
The framing remains the original `p.equation`, whose differential is compared above.
(F l.590–598, 1272–1283). -/
theorem exists_poleSmoothLink (p : LinkPole L) : ∃ n,
    ∃ K : SmoothLinkEmbedding (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, K.range = p.support :=
  ⟨count L, poleSmoothLink L p, range_poleSmoothLink L p⟩

/-- The empty link has zero component circles, including in every pole chart.
(F l.582–586). -/
@[simp] theorem count_empty : count FramedLink.empty = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun c => (Quotient.out c).property.1⟩)

end SphericalLinkCircles
end ExoticS4.Movie
