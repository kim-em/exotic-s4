module

public import ExoticS4.Lib.Annular.FramedExterior
public import ExoticS4.Lib.Annular.IntermediateStringCuts
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import TauCeti.Geometry.Manifold.Boundary.Invariance
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Transverse levels of framed exteriors

For a compact framed tangle, transversality is open in the weak Whitney topology.
The open condition descends to the geometric exterior under smooth source
reparametrization. A family in this quotient need only be continuous
(F 382–384, 399–426).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open CategoryTheory Filter Function Manifold Set TauCeti TopologicalSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney Topology

section RegularValues

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

local notation "HeightMap" => C^∞⟮I, M; 𝓘(ℝ), ℝ⟯

omit [FiniteDimensional ℝ E] in
private theorem regularPoint_iff_chartDerivative_surjective (f : HeightMap) {x₀ x : M}
    (hx : x ∈ (extChartAt I x₀).source) :
    IsRegularPoint I 𝓘(ℝ) f x ↔
      Surjective (fderivWithin ℝ (f ∘ (extChartAt I x₀).symm)
        (extChartAt I x₀).target (extChartAt I x₀ x)) := by
  have hz := (extChartAt I x₀).map_source hx
  have hdiff := (f.contDiffWithinAt_extChartAt (y := 0) hz (by simp)).differentiableWithinAt
    (by simp)
  have hderiv := fderivWithin_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin' hx)
    (I.uniqueDiffOn _ (extChartAt_target_subset_range x₀ hz))
    (by simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp] using hdiff)
  have hr := mfderivRank_eq_finrank_range_fderivWithin (y₀ := 0) f.mdifferentiableAt
    (by simpa only [extChartAt_source] using hx) (by simp)
  rw [isRegularPoint_iff_mfderivRank_eq, hr]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp, hderiv,
    ← Submodule.eq_top_iff_finrank_eq, LinearMap.range_eq_top, ContinuousLinearMap.coe_coe]

private theorem isOpen_regularPoint_heightMap :
    IsOpen {z : HeightMap × M | IsRegularPoint I 𝓘(ℝ) z.1 z.2} := by
  refine isOpen_iff_mem_nhds.2 fun ⟨f, x⟩ hx => ?_
  have hchart := mem_extChartAt_source (I := I) x
  have hz := mem_extChartAt_target (I := I) x
  have hreg := (regularPoint_iff_chartDerivative_surjective f hchart).1 hx
  have hlim := tendsto_fderivWithin_extChartAt (J := 𝓘(ℝ)) (y := 0) (f₀ := f)
    (by simp) hz (by simp)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp] at hlim
  have hev : ∀ᶠ z : HeightMap × E in 𝓝 f ×ˢ 𝓝[(extChartAt I x).target] extChartAt I x x,
      Surjective (fderivWithin ℝ (z.1 ∘ (extChartAt I x).symm)
        (extChartAt I x).target z.2) := hlim (isOpen_setOf_surjective.mem_nhds hreg)
  rw [nhdsWithin_extChartAt_target_eq x, ← map_extChartAt_nhds x,
    Filter.prod_map_right, eventually_map] at hev
  rw [nhds_prod_eq]
  filter_upwards [hev, prod_mem_prod Filter.univ_mem
    (isOpen_extChartAt_source (I := I) x |>.mem_nhds hchart)] with z hz' hsource
  exact (regularPoint_iff_chartDerivative_surjective z.1 hsource.2).2 hz'

private theorem isOpen_regularValue_heightMap [CompactSpace M] :
    IsOpen {z : HeightMap × ℝ | IsRegularValue I 𝓘(ℝ) z.1 z.2} := by
  have h := Movie.isOpen_compact_uniform (isCompact_univ (X := M))
    ((isOpen_ne_fun (ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
        (continuous_fst.fst.prodMk continuous_snd)) continuous_fst.snd).union
      ((isOpen_regularPoint_heightMap (I := I)).preimage
        (continuous_fst.fst.prodMk continuous_snd)))
  simpa only [isRegularValue_iff, mem_univ, true_implies, mem_union, mem_preimage,
    Function.comp_apply, mem_ofPred_eq, ne_eq, or_iff_not_imp_left, not_not] using h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A transverse level meets the core regularly in its interior and misses its
boundary points (F 379–384, 399–401). -/
def IsTransverseLevel (I : ModelWithCorners ℝ E H) (f : M → ℝ) (l : ℝ) : Prop :=
  IsRegularValue I 𝓘(ℝ) f l ∧ l ∉ f '' I.boundary M

/-- Transverse levels vary openly with the smooth height on a compact source
in the weak Whitney topology (F 399–401). -/
theorem isOpen_transverseLevel_heightMap [CompactSpace M] :
    IsOpen {z : HeightMap × ℝ | IsTransverseLevel I z.1 z.2} := by
  have hBoundary := Movie.isOpen_avoidsCutOn
    (fun z : HeightMap × M => z.1 z.2) ContMDiffMap.continuous_eval_manifoldWeakWhitney
    ((I.isClosed_boundary_of_finiteDimensional M).isCompact)
  convert (isOpen_regularValue_heightMap (I := I)).inter hBoundary using 1
  ext z
  simp only [IsTransverseLevel, Movie.AvoidsCutOn, mem_inter_iff, mem_ofPred_eq, mem_image,
    not_exists, not_and]

omit [IsManifold I ∞ M] in
private theorem isTransverseLevel_comp_diffeomorph (d : M ≃ₘ⟮I, I⟯ M) (f : M → ℝ) (l : ℝ) :
    IsTransverseLevel I (f ∘ d) l ↔ IsTransverseLevel I f l := by
  have hb (x : M) : d x ∈ I.boundary M ↔ x ∈ I.boundary M := by
    simp only [ModelWithCorners.boundary, mem_ofPred_eq,
      I.isBoundaryPoint_iff_not_isInteriorPoint]
    exact not_congr (d.toHomeomorph.isInteriorPoint_iff I x)
  have himage : (f ∘ d) '' I.boundary M = f '' I.boundary M := by
    ext y
    exact ⟨fun ⟨x, hx, hy⟩ => ⟨d x, (hb x).2 hx, hy⟩,
      fun ⟨x, hx, hy⟩ => ⟨d.symm x, (hb _).1 ((d.apply_symm_apply x).symm ▸ hx),
        (congrArg f (d.apply_symm_apply x)).trans hy⟩⟩
  rw [IsTransverseLevel, IsTransverseLevel, himage]
  simp only [isRegularValue_iff, isRegularPoint_iff_mfderivRank_eq,
    Diffeomorph.mfderivRank_comp_diffeomorph d (by simp : (∞ : ℕ∞ω) ≠ 0), comp_apply]
  exact and_congr
    ⟨fun h x => (d.apply_symm_apply x) ▸ h (d.symm x), fun h x => h (d x)⟩ Iff.rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A change of height coordinate preserves the transverse intersections at
the corresponding level (F 382–398). -/
theorem isTransverseLevel_comp_heightDiffeomorph (d : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ)
    (f : M → ℝ) (l : ℝ) : IsTransverseLevel I (d ∘ f) (d l) ↔ IsTransverseLevel I f l := by
  have hd (x y : ℝ) : d x = d y ↔ x = y := ⟨fun h =>
    (d.symm_apply_apply x).symm.trans ((congrArg d.symm h).trans (d.symm_apply_apply y)),
    congrArg d⟩
  simp only [IsTransverseLevel, isRegularValue_iff, isRegularPoint_iff_mfderivRank_eq,
    Diffeomorph.mfderivRank_diffeomorph_comp d (by simp : (∞ : ℕ∞ω) ≠ 0), mem_image,
    Function.comp_apply, hd]

end RegularValues

section Exteriors

variable {H M K N V : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]
  [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ModelWithCorners ℝ V K} [IsManifold J ∞ N]
  {ι : Type} {source : SourceCollars I M ι} {target : TargetCollars J N ι}
  {region ends : Set N}

local notation "Exterior" => GeometricFramedExterior source target region ends

/-- The transverse-level predicate on the geometric exterior. Its definition
descends through every smooth change of source parametrization, including
those that permute components. The core and both normal classes stay in the
existing geometric exterior space (F 319–324, 382–401). -/
def GeometricFramedExterior.IsTransverse (height : C^∞⟮J, N; 𝓘(ℝ), ℝ⟯)
    (e : Exterior) (l : ℝ) : Prop :=
  Quot.lift (fun f => IsTransverseLevel I (height ∘ f.val.1) l)
    (fun f g ⟨d, hd⟩ => propext (by
      rw [show height ∘ f.val.1 = (height ∘ g.val.1) ∘ d from
        funext (fun x => congrArg height (hd x).choose.symm)]
      exact isTransverseLevel_comp_diffeomorph d (height ∘ g.val.1) l)) e

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
/-- Evaluation on a representative uses the regular values of its actual
core height (F 382–384, 399–401). -/
theorem GeometricFramedExterior.isTransverse_mk (height : C^∞⟮J, N; 𝓘(ℝ), ℝ⟯)
    (f : FramedExterior source target region ends) (l : ℝ) :
    GeometricFramedExterior.IsTransverse height (Quot.mk _ f) l ↔
      IsTransverseLevel I (height ∘ f.val.1) l := Iff.rfl

variable [CompactSpace M]

/-- A fixed level defines an open set on the geometric exterior quotient.
Continuous families therefore pull it back without a lift to parametrized
embeddings (F 399–401, 421–426). -/
def GeometricFramedExterior.transverseOpen (height : C^∞⟮J, N; 𝓘(ℝ), ℝ⟯)
    (l : ℝ) : Opens Exterior where
  carrier := {e | e.IsTransverse height l}
  is_open' := isOpen_coinduced.mpr
    ((isOpen_transverseLevel_heightMap (I := I)).preimage
      (((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney height).comp
        (continuous_fst.comp continuous_subtypeVal)).prodMk continuous_const))

omit [FiniteDimensional ℝ V] in
/-- Each geometric exterior of compact one-manifold type has an open dense
set of transverse levels. In addition to the critical values, only the
finitely many values at endpoints are excluded (F 382–384, 399–401). -/
theorem GeometricFramedExterior.open_dense_transverseLevels [Finite ι]
    (height : C^∞⟮J, N; 𝓘(ℝ), ℝ⟯) (e : Exterior) :
    IsOpen {l | e.IsTransverse height l} ∧ Dense {l | e.IsTransverse height l} := by
  induction e using Quot.ind with
  | _ f =>
    let u := height.comp f.val.1
    change IsOpen {l | IsTransverseLevel I u l} ∧ Dense {l | IsTransverseLevel I u l}
    have : Finite ↥(I.boundary M) := Finite.of_equiv ι source.endpoint
    have hEnds : (u '' I.boundary M).Finite := (I.boundary M).toFinite.image u
    let critical := {x | I.IsInteriorPoint x ∧ ¬ IsRegularPoint I 𝓘(ℝ) u x}
    have hCritical : IsNullSet 𝓘(ℝ) (u '' critical) :=
      isNullSet_image_of_not_isRegularPoint_of_isInteriorPoint (by simp)
        (fun x _ => u.contMDiff x) (fun _ hx => hx.2) (fun _ hx => hx.1)
    refine ⟨(isOpen_transverseLevel_heightMap (I := I)).preimage
      (continuous_const (y := u) |>.prodMk continuous_id),
      (hCritical.dense_compl.inter_of_isOpen_right
        (hEnds.countable.dense_compl ℝ) hEnds.isClosed.isOpen_compl).mono ?_⟩
    intro l hl
    refine ⟨isRegularValue_iff.2 (fun x hx => ?_), hl.2⟩
    have hInterior : I.IsInteriorPoint x :=
      not_not.mp (fun h => hl.2 ⟨x, (I.isBoundaryPoint_iff_not_isInteriorPoint x).2 h, hx⟩)
    exact not_not.mp fun h => hl.1 ⟨x, ⟨hInterior, h⟩, hx⟩

section Strings

open Annular.IntermediateStringCuts Annular.MeridionalCut
open scoped Simplicial

variable {Y : SimplicialObject TopCat.{0}} {ν : Type} [Finite ν]

/-- Test the actual transverse intersections of an arrow exterior and miss all
its moving infinitesimal input centers (F 385–401, 831–854). -/
def GeometricFramedExterior.arrowLevelOpen (height : C^∞⟮J, N; 𝓘(ℝ), ℝ⟯)
    (exterior : C(Y _⦋1⦌, Exterior)) (centers : ν → C(Y _⦋1⦌, ℝ)) (l : ℝ) :
    Opens (Y _⦋1⦌) :=
  Opens.comap exterior (GeometricFramedExterior.transverseOpen
    (source := source) (target := target) (region := region) (ends := ends) height l) ⊓
    ⟨⋂ i, {a | centers i a ≠ l}, isOpen_iInter_of_finite
      fun i => isOpen_ne_fun (centers i).continuous continuous_const⟩

omit [FiniteDimensional ℝ V] in
private theorem open_dense_arrowLevels [Finite ι] (height : C^∞⟮J, N; 𝓘(ℝ), ℝ⟯)
    (exterior : C(Y _⦋1⦌, Exterior)) (centers : ν → C(Y _⦋1⦌, ℝ)) (a : Y _⦋1⦌) :
    let U := GeometricFramedExterior.arrowLevelOpen (Y := Y) (source := source) (target := target)
      (region := region) (ends := ends) height exterior centers
    IsOpen {l | a ∈ U l} ∧ Dense {l | a ∈ U l} := by
  let U := GeometricFramedExterior.arrowLevelOpen (Y := Y) (source := source) (target := target)
    (region := region) (ends := ends) height exterior centers
  change IsOpen {l | a ∈ U l} ∧ Dense {l | a ∈ U l}
  have h := GeometricFramedExterior.open_dense_transverseLevels (source := source)
    (target := target) (region := region) (ends := ends) height (exterior a)
  have he : {l | a ∈ U l} =
      {l | (exterior a).IsTransverse height l} ∩ ⋂ i, {centers i a}ᶜ := by
    ext l
    change ((exterior a).IsTransverse height l ∧
      a ∈ ⋂ i, {a | centers i a ≠ l}) ↔ _
    simp only [mem_iInter, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_singleton_iff, ne_comm]
  rw [he]
  have hOpen : IsOpen (⋂ i, {centers i a}ᶜ) :=
    isOpen_iInter_of_finite fun _ => isOpen_compl_singleton
  exact ⟨h.1.inter hOpen, h.2.inter_of_isOpen_right
    (dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton)
      (fun _ => dense_compl_singleton _)) hOpen⟩

omit [FiniteDimensional ℝ V] in
/-- For a simplicial family with a continuous geometric realization of its
arrows in this exterior space, the ordered cut resolution is a relative
quasi-isomorphism in every string length. Long edges test composites, and
the face family uses exactly the same opens pulled back along its inclusion
(F 399–426, 831–854). -/
theorem GeometricFramedExterior.quasiIso_relativeStringAugmentation [Finite ι]
    (height : C^∞⟮J, N; 𝓘(ℝ), ℝ⟯)
    (exterior : C(Y _⦋1⦌, Exterior)) (centers : ν → C(Y _⦋1⦌, ℝ))
    {X : SimplicialObject TopCat.{0}} (face : X ⟶ Y) (k : Type) [CommRing k]
    {levels : Set ℝ} (hLevels : IsOpen levels) (hNonempty : levels.Nonempty) :
    let U := GeometricFramedExterior.arrowLevelOpen (Y := Y) (source := source) (target := target)
      (region := region) (ends := ends) height exterior centers
    let V := restrictLevels U levels
    QuasiIso (relativeSharedAugmentation
      (U₀ := fun l => Opens.comap (face.app (Opposite.op ⦋1⦌)).hom (V l)) (V₀ := V)
      face (fun _ _ hx => hx) k) := by
  let U := GeometricFramedExterior.arrowLevelOpen (Y := Y) (source := source) (target := target)
    (region := region) (ends := ends) height exterior centers
  apply quasiIso_relativeSharedAugmentation_comap
  intro n y
  obtain ⟨l, hl, hy⟩ := exists_sharedLevel Y U
    (fun a => (open_dense_arrowLevels (Y := Y) (source := source) height exterior centers a).1)
    (fun a => (open_dense_arrowLevels (Y := Y) (source := source) height exterior centers a).2)
    hLevels hNonempty n y
  exact ⟨l, mem_iInter.mpr fun edge => by
    simpa only [restrictLevels, ite_eq_left hl] using mem_iInter.mp hy edge⟩

end Strings

end Exteriors

end ExoticS4.Annular
