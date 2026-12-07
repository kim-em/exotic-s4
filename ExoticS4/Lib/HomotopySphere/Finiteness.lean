module

public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.EulerOpenCover
public import ExoticS4.Lib.HomotopySphere.NestedSubspaces
public import ExoticS4.Lib.HomotopySphere.DifferentialTopology.ManifoldRetracts

/-!
# Finiteness of the homology of a compact smooth manifold

A compact smooth manifold is a retract of a finite union of open balls in a Euclidean space.
Such a union has finite-dimensional rational homology by Mayer-Vietoris, hence so does the
manifold.
-/

@[expose] public section

open Set Topology
open OAI OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular

namespace ExoticS4.HomotopySphere

section Unions

variable {V : Type} [TopologicalSpace V]

/-- Mayer-Vietoris for two open subsets, in terms of the existence of an Euler characteristic. -/
theorem exists_euler_union {U₁ U₂ : Set V} (h₁ : IsOpen U₁) (h₂ : IsOpen U₂)
    (e₁ : ∃ e, HasEulerCharacteristic ℚ U₁ e) (e₂ : ∃ e, HasEulerCharacteristic ℚ U₂ e)
    (e₃ : ∃ e, HasEulerCharacteristic ℚ ↥(U₁ ∩ U₂) e) :
    ∃ e, HasEulerCharacteristic ℚ ↥(U₁ ∪ U₂) e := by
  obtain ⟨a, ha⟩ := e₁
  obtain ⟨b, hb⟩ := e₂
  obtain ⟨c, hc⟩ := e₃
  let A : Set ↥(U₁ ∪ U₂) := subtypePreimage U₁ (U₁ ∪ U₂)
  let B : Set ↥(U₁ ∪ U₂) := subtypePreimage U₂ (U₁ ∪ U₂)
  have hA : IsOpen A := h₁.preimage continuous_subtypeVal
  have hB : IsOpen B := h₂.preimage continuous_subtypeVal
  refine ⟨a + b - c, HasEulerCharacteristic.open_cover (A := A) (B := B) ?_ ?_ ?_ ?_⟩
  · rw [hA.interior_eq, hB.interior_eq]
    rintro ⟨x, hx | hx⟩ _
    · exact Or.inl hx
    · exact Or.inr hx
  · exact ha.homeomorph (nestedSubtypeHomeomorph subset_union_left).symm
  · exact hb.homeomorph (nestedSubtypeHomeomorph subset_union_right).symm
  · have : A ∩ B = subtypePreimage (U₁ ∩ U₂) (U₁ ∪ U₂) := rfl
    rw [this]
    exact hc.homeomorph
      (nestedSubtypeHomeomorph (inter_subset_left.trans subset_union_left)).symm

end Unions

section Convex

variable {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V]

theorem exists_euler_of_convex {C : Set V} (hC : Convex ℝ C) :
    ∃ e, HasEulerCharacteristic ℚ C e := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, HasEulerCharacteristic.empty⟩
  · have := hC.contractibleSpace hne
    exact ⟨1, HasEulerCharacteristic.contractible⟩

/-- A finite union of convex open sets has finite-dimensional rational homology, vanishing in
large degrees. -/
theorem exists_euler_biUnion_convex {ι : Type} (s : Finset ι) :
    ∀ C : ι → Set V, (∀ i ∈ s, IsOpen (C i) ∧ Convex ℝ (C i)) →
      ∃ e, HasEulerCharacteristic ℚ ↥(⋃ i ∈ s, C i) e := by
  classical
  have key : ∀ S T : Set V, S = T → (∃ e, HasEulerCharacteristic ℚ ↥S e) →
      ∃ e, HasEulerCharacteristic ℚ ↥T e := by
    rintro S _ rfl h
    exact h
  induction s using Finset.induction_on with
  | empty =>
    intro C _
    exact key ∅ _ (by simp) ⟨0, HasEulerCharacteristic.empty⟩
  | insert a s ha ih =>
    intro C hC
    have hs : ∀ i ∈ s, IsOpen (C i) ∧ Convex ℝ (C i) := fun i hi ↦
      hC i (Finset.mem_insert_of_mem hi)
    have ha' := hC a (Finset.mem_insert_self a s)
    refine key (C a ∪ ⋃ i ∈ s, C i) _ (Finset.set_biUnion_insert a s C).symm
      (exists_euler_union ha'.1 (isOpen_biUnion fun i hi ↦ (hs i hi).1)
        (exists_euler_of_convex ha'.2) (ih C hs) ?_)
    refine key (⋃ i ∈ s, C a ∩ C i) _ (Set.inter_iUnion₂ _ _).symm (ih _ fun i hi ↦ ?_)
    exact ⟨ha'.1.inter (hs i hi).1, ha'.2.inter (hs i hi).2⟩

end Convex

section Retract

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]

private theorem injective_homologyMap_of_retract (i : C(X, W)) (r : C(W, X))
    (h : r.comp i = ContinuousMap.id X) (n : ℕ) :
    Function.Injective ((mapChains i (k := ℚ)).homologyMap n) := by
  apply Function.LeftInverse.injective (g := (mapChains r (k := ℚ)).homologyMap n)
  intro x
  rw [← LinearMap.comp_apply, ← AugmentedComplex.Hom.homologyMap_comp, map_comp, h, map_id,
    AugmentedComplex.Hom.homologyMap_id, LinearMap.id_apply]

/-- A retract of a space with finite-dimensional rational homology has finite-dimensional
rational homology. -/
theorem finiteDimensional_of_retract (i : C(X, W)) (r : C(W, X))
    (h : r.comp i = ContinuousMap.id X) (hW : ∃ e, HasEulerCharacteristic ℚ W e) (n : ℕ) :
    FiniteDimensional ℚ ((chain ℚ X).H n) := by
  obtain ⟨e, he⟩ := hW
  have := he.finite n
  exact Module.Finite.of_injective _ (injective_homologyMap_of_retract i r h n)

/-- A retract of a space with finite Euler characteristic has finite rational homology,
vanishing in sufficiently high degrees. -/
theorem finiteHomology_of_retract (i : C(X, W)) (r : C(W, X))
    (h : r.comp i = ContinuousMap.id X) (hW : ∃ e, HasEulerCharacteristic ℚ W e) :
    (chain ℚ X).FiniteHomology := by
  refine ⟨finiteDimensional_of_retract i r h hW, ?_⟩
  obtain ⟨e, he⟩ := hW
  filter_upwards [he.eventually_vanishes] with n hn
  let _ := AugmentedComplex.vanishes_iff.mp hn
  exact AugmentedComplex.vanishes_iff.mpr (injective_homologyMap_of_retract i r h n).subsingleton

end Retract

section Manifold

open scoped Manifold ContDiff
open OAI.DifferentialTopology OAI.GeometricTopology.SmoothEmbedding

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [CompactSpace X] [T2Space X]
  [IsManifold I ∞ X]

include I in
/-- The rational singular homology of a compact smooth manifold is finite-dimensional in
each degree and vanishes in sufficiently high degrees. -/
theorem finiteHomology_of_manifold : (chain ℚ X).FiniteHomology := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact (HasEulerCharacteristic.empty (k := ℚ) (X := X)).toFiniteHomology
  obtain ⟨g, -, -⟩ := exists_retract_of_manifold I (X := X)
  have hcont : ∀ x : X, ∃ ε > 0, ∀ y ∈ Metric.ball (g.embed x) ε, ContinuousAt g.retract y := by
    intro x
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (g.smoothProjection x)
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    exact g.isEmbedding.isInducing.continuousAt_iff.2 (hball y hy).continuousAt
  choose ε hε hcont using hcont
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ g.embed ⁻¹' Metric.ball (g.embed x) (ε x))
    (fun x ↦ Metric.isOpen_ball.preimage g.isEmbedding.continuous)
    (fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self (hε x)⟩)
  let W : Set g.Ambient := ⋃ x ∈ t, Metric.ball (g.embed x) (ε x)
  have hW : ∃ e, HasEulerCharacteristic ℚ W e :=
    exists_euler_biUnion_convex t _ fun x _ ↦ ⟨Metric.isOpen_ball, convex_ball _ _⟩
  have hmem : ∀ x : X, g.embed x ∈ W := fun x ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_iUnion₂.2 ⟨y, hy, hxy⟩
  let i : C(X, W) := ⟨fun x ↦ ⟨g.embed x, hmem x⟩, g.isEmbedding.continuous.subtype_mk _⟩
  let r : C(W, X) := ⟨fun w ↦ g.retract w.val, continuous_iff_continuousAt.2 fun w ↦ by
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 w.property
    exact (hcont y w.val hwy).comp continuous_subtypeVal.continuousAt⟩
  exact finiteHomology_of_retract i r (ContinuousMap.ext fun x ↦ g.retract_embed x) hW

include I in
/-- The rational singular homology of a compact smooth manifold is finite-dimensional. -/
theorem finiteDimensional_homology_of_manifold (n : ℕ) :
    FiniteDimensional ℚ ((chain ℚ X).H n) := (finiteHomology_of_manifold I).finite n

end Manifold

end ExoticS4.HomotopySphere
