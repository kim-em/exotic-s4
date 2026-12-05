module

public import ExoticS4.Lib.HomotopySphere.Main
public import ExoticS4.Lib.HomotopySphere.MathlibComparison
public import ExoticS4.Lib.HomotopySphere.Finiteness

/-!
# Homotopy-sphere recognition in terms of Mathlib's singular homology

The results of `ExoticS4.Lib.HomotopySphere.Main`, restated for
`AlgebraicTopology.singularHomologyFunctor` through the comparison of
`ExoticS4.Lib.HomotopySphere.MathlibComparison`.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology
open OAI OAI.AlgebraicTopology

namespace ExoticS4.HomotopySphere

/-- Mathlib's singular homology `H_i(X; R)` of a space in universe zero. -/
noncomputable abbrev singularHomology (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]
    (i : ℕ) : ModuleCat.{0} R :=
  ((singularHomologyFunctor (ModuleCat.{0} R) i).obj (ModuleCat.of R R)).obj (TopCat.of X)

section

variable (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]

/-- Mathlib's singular homology agrees with the singular homology of the recognition library. -/
noncomputable def singularHomologyEquiv (i : ℕ) :
    singularHomology R X i ≃ₗ[R] SingularChains.Homology R X i :=
  homologyEquiv R X i

theorem isZero_singularHomology_iff (i : ℕ) :
    Limits.IsZero (singularHomology R X i) ↔ Subsingleton (SingularChains.Homology R X i) :=
  ModuleCat.isZero_iff_subsingleton.trans (singularHomologyEquiv R X i).toEquiv.subsingleton_congr

/-- A simply connected space has vanishing first singular homology. -/
theorem isZero_singularHomology_one [SimplyConnectedSpace X] :
    Limits.IsZero (singularHomology R X 1) :=
  (isZero_singularHomology_iff R X 1).2 (SingularChains.Paths.vanishes_first R)

end

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [CompactSpace X] [T2Space X] [SimplyConnectedSpace X]

/-- A closed simply connected topological four-manifold with `H₂(X; ℤ) = 0`, in Mathlib's
singular homology, is homotopy equivalent to the four-sphere. -/
theorem homotopyEquiv_sphere_of_isZero_singularHomology_two
    (h₂ : Limits.IsZero (singularHomology ℤ X 2)) :
    Nonempty (ContinuousMap.HomotopyEquiv X
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)) :=
  homotopyEquiv_sphere_of_H2 ((isZero_singularHomology_iff ℤ X 2).1 h₂)

/-- On a closed simply connected topological four-manifold, `H₂(X; ℚ) = 0` implies
`H₂(X; ℤ) = 0`. -/
theorem H2_of_rational (h : Subsingleton (SingularChains.Homology ℚ X 2)) :
    Subsingleton (SingularChains.Homology ℤ X 2) := by
  have hq : (AugmentedSingular.chain ℚ X).Vanishes 3 := AugmentedComplex.vanishes_iff.mpr h
  have hz := (AugmentedSingular.singular X).integral_vanishing hq fun _ _ ↦
    AugmentedSingular.LocalHomology.vanishes_below_top_degree euclideanAtlas (by omega)
  exact AugmentedComplex.vanishes_iff.mp hz

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [CompactSpace X] [T2Space X] in
theorem finrank_singularHomology_zero :
    Module.finrank ℚ (singularHomology ℚ X 0) = 1 := by
  have e : SingularChains.Homology ℚ X 0 ≃ₗ[ℚ] ℚ :=
    (AugmentedSingular.Paths.hom0 (k := ℚ) (X := X)).some
  exact ((singularHomologyEquiv ℚ X 0).trans e).finrank_eq.trans (Module.finrank_self ℚ)

theorem isZero_singularHomology_three (R : Type) [CommRing R] :
    Limits.IsZero (singularHomology R X 3) := by
  rw [isZero_singularHomology_iff]
  exact AugmentedComplex.vanishes_iff.mp
    (AugmentedSingular.LocalHomology.vanishes_below_top_degree (k := R) euclideanAtlas (by omega))

theorem finrank_singularHomology_four :
    Module.finrank ℚ (singularHomology ℚ X 4) = 1 := by
  have e : SingularChains.Homology ℚ X 4 ≃ₗ[ℚ] ℚ :=
    (AugmentedSingular.LocalHomology.top_homology_rank_one (k := ℚ) (X := X) euclideanAtlas
      (by omega)).some
  exact ((singularHomologyEquiv ℚ X 4).trans e).finrank_eq.trans (Module.finrank_self ℚ)

omit [SimplyConnectedSpace X] in
theorem isZero_singularHomology_of_gt (R : Type) [CommRing R] (i : ℕ) (hi : 4 < i) :
    Limits.IsZero (singularHomology R X i) := by
  rw [isZero_singularHomology_iff]
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) X
  exact LocalHomology.Orientation.vanishes_above_dimension R (n := 3) hasEuclideanAtlas i
    (by omega)

/-- On a closed simply connected topological four-manifold with `H₂(X; ℚ)` finite-dimensional,
Euler characteristic two forces `H₂(X; ℤ) = 0`. The finiteness hypothesis is needed because
`Module.finrank` is zero on infinite-dimensional spaces. -/
theorem isZero_singularHomology_two_of_euler
    (hfin : Module.Finite ℚ (singularHomology ℚ X 2))
    (hχ : ∑ i ∈ Finset.range 5,
      (-1 : ℤ) ^ i * (Module.finrank ℚ (singularHomology ℚ X i) : ℤ) = 2) :
    Limits.IsZero (singularHomology ℤ X 2) := by
  have h1 : Module.finrank ℚ (singularHomology ℚ X 1) = 0 := by
    have := ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomology_one ℚ X)
    exact Module.finrank_zero_of_subsingleton
  have h3 : Module.finrank ℚ (singularHomology ℚ X 3) = 0 := by
    have := ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomology_three (X := X) ℚ)
    exact Module.finrank_zero_of_subsingleton
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, finrank_singularHomology_zero, h1, h3,
    finrank_singularHomology_four] at hχ
  have h2 : Module.finrank ℚ (singularHomology ℚ X 2) = 0 := by omega
  have hs : Subsingleton (singularHomology ℚ X 2) := Module.finrank_zero_iff.1 h2
  rw [isZero_singularHomology_iff]
  exact H2_of_rational ((singularHomologyEquiv ℚ X 2).toEquiv.subsingleton_congr.1 hs)

section Finite

open scoped Manifold ContDiff

/-- The zeroth rational singular homology of a path-connected space is finite-dimensional. -/
theorem finite_singularHomology_zero (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    Module.Finite ℚ (singularHomology ℚ X 0) :=
  have e : SingularChains.Homology ℚ X 0 ≃ₗ[ℚ] ℚ :=
    (AugmentedSingular.Paths.hom0 (k := ℚ) (X := X)).some
  Module.Finite.equiv ((singularHomologyEquiv ℚ X 0).trans e).symm

/-- The rational singular homology of a compact smooth manifold without boundary is
finite-dimensional in positive degrees. -/
theorem finite_singularHomology_succ_of_manifold {E H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] (X : Type) [TopologicalSpace X] [ChartedSpace H X] [CompactSpace X]
    [T2Space X] [IsManifold I ∞ X] (i : ℕ) : Module.Finite ℚ (singularHomology ℚ X (i + 1)) :=
  have : FiniteDimensional ℚ (SingularChains.Homology ℚ X (i + 1)) :=
    finiteDimensional_homology_of_manifold (X := X) I (i + 2)
  Module.Finite.equiv (singularHomologyEquiv ℚ X (i + 1)).symm

end Finite

end ExoticS4.HomotopySphere
