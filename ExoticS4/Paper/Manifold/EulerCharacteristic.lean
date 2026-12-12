/-
Mayer-Vietoris additivity for `eulerChar4`, circle-factor vanishing, C6 block corollaries,
and the knot-bar decomposition theorem `eulerChar4 X = 2` (Paper X, Section 2, C6 / I.4 / Prop 2.3).
-/
module

public import ExoticS4.Lib.Interfaces.HomotopySphere
public import ExoticS4.Lib.HomotopySphere.SingularChains.MayerVietoris
public import ExoticS4.Lib.HomotopySphere.SingularChains.ExactSequence
public import ExoticS4.Lib.HomotopySphere.SingularChains.Cone
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.EulerOpenCover
public import ExoticS4.Paper.Construction
public import ExoticS4.Paper.Manifold.Corner
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Circle

/-!
# Mayer–Vietoris Euler characteristic and `eulerChar4 X = 2` for knot-bar four-manifolds

This file develops the rational singular Euler characteristic `eulerChar4` directly from the
Mayer–Vietoris long exact sequence of singular homology (`SingularChains.MayerVietoris`,
`SingularChains.ExactSequence`) and its comparison with Mathlib's singular homology
(`HomotopySphere.singularHomologyEquiv`), establishing the C6 / node I.4 / Proposition 2.3
Euler-characteristic calculation for knot-bar four-manifolds (Paper X, l.705–715, 889–907).

## Main results

1. **Mayer–Vietoris additivity for `eulerChar4`**:
   * `partialEulerSum_shortExact`: exact alternating-sum rank-nullity identity for any short exact
     sequence of chain complexes over a field `k`, with explicit connecting-map defect
     `(-1)^N * finrank (range (s.connectingMap N))`.
   * `eulerChar4_mayerVietoris` and `eulerChar4_mayerVietoris_of_inter_four`: for any space `X`
     covered by open sets `U, V` with finite-dimensional `ratHomology` in degrees `< 5`, if either
     `H₅(X; ℚ) = 0` or `H₄(U ∩ V; ℚ) = 0`, then
     `eulerChar4 X + eulerChar4 ↥(U ∩ V) = eulerChar4 ↥U + eulerChar4 ↥V`.
   * `eulerChar4_mayerVietoris_closedSmooth4` and `eulerChar4_openGlue_of_source_four`:
     specializations to closed smooth four-manifolds and `OpenGlue` spaces.

2. **Circle-factor vanishing via Mayer–Vietoris**:
   * `interArcsHomeomorph`, `interArcsHomotopyEquiv`: the overlap of the two contractible open
     arcs covering `Circle` is homeomorphic to `Bool × Ioo (-1) 1` and homotopy equivalent to
     `Bool × I`.
   * `eulerChar4_circle_prod` and `eulerChar4_circle_prod_of_isZero_five`:
     `eulerChar4 (Circle × Y) = 0` whenever `Y` has finite-dimensional `ratHomology` in degrees
     `< 5` and either `H₄(Y; ℚ) = 0` or `H₅(Circle × Y; ℚ) = 0`.

3. **Geometric C6 block corollaries**:
   * `eulerChar4_circle_circle_prod`, `eulerChar4_torusCap`, `eulerChar4_torusCap_collar`:
     vanishing for `T² × Y`, every `TorusCap X` (`T² × D²`), and its punctured collar.
   * `eulerChar4_handleBar`, `eulerChar4_placedHandleBar`, `eulerChar4_seamOverlap`:
     vanishing for every handle/cable bar `Circle × H` and every `Circle × S` seam overlap.
   * `eulerChar4_puncturedPlane`, `eulerChar4_pairOfPants`, `eulerChar4_fourHoledSphere`,
     `eulerChar4_pantsBundle_of_slitCover`, `eulerChar4_bundleSpace`, `eulerChar4_oSpace`:
     `χ(pants) = -1`, `χ(F) = -2`, and `eulerChar4 BundleSpace = eulerChar4 OSpace = 2`.

4. **Knot-bar decomposition theorem & `KnotBarSphere.euler`**:
   * `eulerChar4_filtration_invariant`: attaching finitely many open pieces of Euler
     characteristic `0` along overlaps of Euler characteristic `0` with `H₄ = 0` preserves
     `eulerChar4`.
   * `eulerChar4_eq_exterior_of_torusCaps`: for any `X : ClosedSmooth4` and pairwise disjoint
     `TorusCap X`s, `eulerChar4 X = eulerChar4 ↥(⋃ j, (cap j).closedDisk)ᶜ` (`χ(X) = χ(W)`).
   * `KnotBarEulerCover.eulerChar4_eq_two`: any closed smooth four-manifold admitting an iterated
     open-cover decomposition `X = O ∪ (bars & caps)` with `eulerChar4 O = 2` and `Circle`-factor
     bars, caps, and pairwise overlaps satisfies `eulerChar4 X = 2`, directly discharging
     `KnotBarSphere.euler` and yielding `Nonempty (ContinuousMap.HomotopyEquiv X S4)` when
     `SimplyConnectedSpace X`.
-/

@[expose] public section

open Set Topology CategoryTheory
open OAI.AlgebraicTopology
open scoped unitInterval BigOperators

namespace ExoticS4.EulerCharacteristic

noncomputable section

/-! ### Section 1: Homotopy invariance, basic spaces, and disjoint unions -/

/-- Homotopy equivalences induce linear equivalences on `ratHomology`. -/
def ratHomologyEquivOfHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    ratHomology X n ≃ₗ[ℚ] ratHomology Y n :=
  (HomotopySphere.singularHomologyEquiv ℚ X n).trans <|
    ((SingularChains.inducedMap ℚ e.toFun).homologyEquiv
      (SingularChains.Homology.via_he ℚ e) n).trans
      (HomotopySphere.singularHomologyEquiv ℚ Y n).symm

/-- Homeomorphisms induce linear equivalences on `ratHomology`. -/
def ratHomologyEquivOfHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (n : ℕ) :
    ratHomology X n ≃ₗ[ℚ] ratHomology Y n :=
  ratHomologyEquivOfHomotopyEquiv e.toHomotopyEquiv n

theorem finite_ratHomology_of_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {n : ℕ} (h : Module.Finite ℚ (ratHomology X n)) :
    Module.Finite ℚ (ratHomology Y n) :=
  Module.Finite.equiv (ratHomologyEquivOfHomotopyEquiv e n)

theorem finite_ratHomology_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {n : ℕ} (h : Module.Finite ℚ (ratHomology X n)) :
    Module.Finite ℚ (ratHomology Y n) :=
  finite_ratHomology_of_homotopyEquiv e.toHomotopyEquiv h

theorem isZero_ratHomology_of_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {n : ℕ} (h : Limits.IsZero (ratHomology X n)) :
    Limits.IsZero (ratHomology Y n) := by
  rw [ModuleCat.isZero_iff_subsingleton] at h ⊢
  exact (ratHomologyEquivOfHomotopyEquiv e n).toEquiv.subsingleton_congr.mp h

theorem isZero_ratHomology_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {n : ℕ} (h : Limits.IsZero (ratHomology X n)) :
    Limits.IsZero (ratHomology Y n) :=
  isZero_ratHomology_of_homotopyEquiv e.toHomotopyEquiv h

/-- `eulerChar4` is invariant under homotopy equivalence. -/
theorem eulerChar4_eq_of_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    eulerChar4 X = eulerChar4 Y := by
  unfold eulerChar4
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(ratHomologyEquivOfHomotopyEquiv e i).finrank_eq]

/-- `eulerChar4` is invariant under homeomorphism. -/
theorem eulerChar4_eq_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    eulerChar4 X = eulerChar4 Y :=
  eulerChar4_eq_of_homotopyEquiv e.toHomotopyEquiv

/-- Homotopy equivalence on disjoint topological sums `X₁ ⊕ X₂ ≃ₕ Y₁ ⊕ Y₂`. -/
def sumCongrHomotopyEquiv {X₁ X₂ Y₁ Y₂ : Type}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (e₁ : ContinuousMap.HomotopyEquiv X₁ Y₁) (e₂ : ContinuousMap.HomotopyEquiv X₂ Y₂) :
    ContinuousMap.HomotopyEquiv (X₁ ⊕ X₂) (Y₁ ⊕ Y₂) where
  toFun := ⟨Sum.map e₁.toFun e₂.toFun, e₁.toFun.continuous.sumMap e₂.toFun.continuous⟩
  invFun := ⟨Sum.map e₁.invFun e₂.invFun, e₁.invFun.continuous.sumMap e₂.invFun.continuous⟩
  left_inv := by
    obtain ⟨H₁⟩ := e₁.left_inv
    obtain ⟨H₂⟩ := e₂.left_inv
    refine ⟨{
      toFun := fun p ↦ p.2.elim (fun x ↦ Sum.inl (H₁ (p.1, x))) (fun x ↦ Sum.inr (H₂ (p.1, x)))
      continuous_toFun := by
        let e : I × (X₁ ⊕ X₂) ≃ₜ (I × X₁) ⊕ (I × X₂) := Homeomorph.prodSumDistrib
        have hc : Continuous (fun q : (I × X₁) ⊕ (I × X₂) ↦
            q.elim (fun p ↦ Sum.inl (H₁ p)) (fun p ↦ Sum.inr (H₂ p))) :=
          Continuous.sumElim (continuous_inl.comp H₁.continuous) (continuous_inr.comp H₂.continuous)
        exact (hc.comp e.continuous).congr fun ⟨t, s⟩ ↦ by cases s <;> rfl
      map_zero_left := fun s ↦ by
        cases s with
        | inl x => simp
        | inr x => simp
      map_one_left := fun s ↦ by
        cases s with
        | inl x => simp
        | inr x => simp
    }⟩
  right_inv := by
    obtain ⟨H₁⟩ := e₁.right_inv
    obtain ⟨H₂⟩ := e₂.right_inv
    refine ⟨{
      toFun := fun p ↦ p.2.elim (fun y ↦ Sum.inl (H₁ (p.1, y))) (fun y ↦ Sum.inr (H₂ (p.1, y)))
      continuous_toFun := by
        let e : I × (Y₁ ⊕ Y₂) ≃ₜ (I × Y₁) ⊕ (I × Y₂) := Homeomorph.prodSumDistrib
        have hc : Continuous (fun q : (I × Y₁) ⊕ (I × Y₂) ↦
            q.elim (fun p ↦ Sum.inl (H₁ p)) (fun p ↦ Sum.inr (H₂ p))) :=
          Continuous.sumElim (continuous_inl.comp H₁.continuous) (continuous_inr.comp H₂.continuous)
        exact (hc.comp e.continuous).congr fun ⟨t, s⟩ ↦ by cases s <;> rfl
      map_zero_left := fun s ↦ by
        cases s with
        | inl y => simp
        | inr y => simp
      map_one_left := fun s ↦ by
        cases s with
        | inl y => simp
        | inr y => simp
    }⟩

/-- Homotopy equivalence `X × Y ≃ₕ Y` when `X` is contractible. -/
def prodContractibleLeftEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] : ContinuousMap.HomotopyEquiv (X × Y) Y :=
  ((Classical.choice (ContractibleSpace.hequiv_unit X)).prodCongr
    (ContinuousMap.HomotopyEquiv.refl Y)).trans
    ((Homeomorph.prodComm Unit Y).trans (Homeomorph.prodUnique Y Unit)).toHomotopyEquiv

/-- Homotopy equivalence `X × Y ≃ₕ X` when `Y` is contractible. -/
def prodContractibleRightEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] : ContinuousMap.HomotopyEquiv (X × Y) X :=
  (Homeomorph.prodComm X Y).toHomotopyEquiv.trans (prodContractibleLeftEquiv Y X)

theorem eulerChar4_prod_contractible_left (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] :
    eulerChar4 (X × Y) = eulerChar4 Y :=
  eulerChar4_eq_of_homotopyEquiv (prodContractibleLeftEquiv X Y)

theorem eulerChar4_prod_contractible_right (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] :
    eulerChar4 (X × Y) = eulerChar4 X :=
  eulerChar4_eq_of_homotopyEquiv (prodContractibleRightEquiv X Y)

/-- An empty space has vanishing singular homology in all degrees. -/
theorem ratHomology_empty_isZero (X : Type) [TopologicalSpace X] [IsEmpty X] (n : ℕ) :
    Limits.IsZero (ratHomology X n) := by
  change Limits.IsZero (HomotopySphere.singularHomology ℚ X n)
  rw [HomotopySphere.isZero_singularHomology_iff]
  have hempty : IsEmpty (SingularChains.SingularSimplex X n) :=
    ⟨fun f ↦ isEmptyElim (f (SimplexGeometry.simplexSet.vertex (0 : Fin (n + 1))))⟩
  have hsub : Subsingleton (SingularChains.Chains ℚ X n) := inferInstance
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := (SingularChains.singularComplex ℚ X).exists_representative n a
  obtain ⟨y, hy, rfl⟩ := (SingularChains.singularComplex ℚ X).exists_representative n b
  have hxy : x = y := @Subsingleton.elim _ hsub x y
  subst hxy
  rfl

theorem finite_ratHomology_empty (X : Type) [TopologicalSpace X] [IsEmpty X] (n : ℕ) :
    Module.Finite ℚ (ratHomology X n) := by
  have : Subsingleton (ratHomology X n) :=
    ModuleCat.isZero_iff_subsingleton.mp (ratHomology_empty_isZero X n)
  infer_instance

theorem eulerChar4_empty (X : Type) [TopologicalSpace X] [IsEmpty X] :
    eulerChar4 X = 0 := by
  unfold eulerChar4
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have : Subsingleton (ratHomology X i) :=
    ModuleCat.isZero_iff_subsingleton.mp (ratHomology_empty_isZero X i)
  simp [Module.finrank_zero_of_subsingleton]

/-- A contractible space has vanishing rational singular homology in positive degrees. -/
theorem ratHomology_contractible_succ_isZero (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) : Limits.IsZero (ratHomology X (n + 1)) := by
  change Limits.IsZero (HomotopySphere.singularHomology ℚ X (n + 1))
  rw [HomotopySphere.isZero_singularHomology_iff]
  exact SingularChains.Chains.vanishes_of_contractible ℚ n

/-- A path-connected space has `dim H₀(X; ℚ) = 1`. -/
theorem finrank_ratHomology_zero_of_pathConnected (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] : Module.finrank ℚ (ratHomology X 0) = 1 :=
  ((HomotopySphere.singularHomologyEquiv ℚ X 0).trans
    (SingularChains.Homology.degreeZeroEquiv ℚ X)).finrank_eq.trans (Module.finrank_self ℚ)

theorem finite_ratHomology_of_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) : Module.Finite ℚ (ratHomology X n) := by
  cases n with
  | zero =>
    exact HomotopySphere.finite_singularHomology_zero X
  | succ n =>
    have : Subsingleton (ratHomology X (n + 1)) :=
      ModuleCat.isZero_iff_subsingleton.mp (ratHomology_contractible_succ_isZero X n)
    infer_instance

/-- Every contractible space has `eulerChar4 X = 1`. -/
theorem eulerChar4_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    eulerChar4 X = 1 := by
  have hz (n : ℕ) : Module.finrank ℚ (ratHomology X (n + 1)) = 0 := by
    have : Subsingleton (ratHomology X (n + 1)) :=
      ModuleCat.isZero_iff_subsingleton.mp (ratHomology_contractible_succ_isZero X n)
    exact Module.finrank_zero_of_subsingleton
  simp only [eulerChar4, Finset.sum_range_succ, Finset.sum_range_zero,
    finrank_ratHomology_zero_of_pathConnected, hz]
  norm_num

/-- Singular homology splits over a disjoint open cover `U ∪ V = univ`. -/
def ratHomologyEquivDisjointCover {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (hd : Disjoint U V) (n : ℕ) :
    (ratHomology ↥U n × ratHomology ↥V n) ≃ₗ[ℚ] ratHomology X n :=
  (LinearEquiv.prodCongr
    (HomotopySphere.singularHomologyEquiv ℚ ↥U n)
    (HomotopySphere.singularHomologyEquiv ℚ ↥V n)).trans <|
    (SingularChains.Excision.disjointUnionEquiv ℚ hd hU hV hUV n).trans
      (HomotopySphere.singularHomologyEquiv ℚ X n).symm

theorem finite_ratHomology_disjointCover {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (hd : Disjoint U V) {n : ℕ}
    (hfinU : Module.Finite ℚ (ratHomology ↥U n))
    (hfinV : Module.Finite ℚ (ratHomology ↥V n)) :
    Module.Finite ℚ (ratHomology X n) :=
  Module.Finite.equiv (ratHomologyEquivDisjointCover hU hV hUV hd n)

theorem isZero_ratHomology_disjointCover {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (hd : Disjoint U V) {n : ℕ}
    (hzU : Limits.IsZero (ratHomology ↥U n))
    (hzV : Limits.IsZero (ratHomology ↥V n)) :
    Limits.IsZero (ratHomology X n) := by
  rw [ModuleCat.isZero_iff_subsingleton] at hzU hzV ⊢
  exact (ratHomologyEquivDisjointCover hU hV hUV hd n).toEquiv.subsingleton_congr.mp inferInstance

/-- `eulerChar4` is additive over a disjoint open cover. -/
theorem eulerChar4_disjointCover {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (hd : Disjoint U V)
    (hfinU : ∀ i < 5, Module.Finite ℚ (ratHomology ↥U i))
    (hfinV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥V i)) :
    eulerChar4 X = eulerChar4 ↥U + eulerChar4 ↥V := by
  unfold eulerChar4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < 5 := Finset.mem_range.mp hi
  have := hfinU i hi'
  have := hfinV i hi'
  have hr : Module.finrank ℚ (ratHomology X i) =
      Module.finrank ℚ (ratHomology ↥U i) + Module.finrank ℚ (ratHomology ↥V i) := by
    rw [← (ratHomologyEquivDisjointCover hU hV hUV hd i).finrank_eq, Module.finrank_prod]
  rw [hr, Nat.cast_add, mul_add]

/-- Singular homology of a disjoint topological sum `X ⊕ Y`. -/
def ratHomologyEquivSum (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    (ratHomology X n × ratHomology Y n) ≃ₗ[ℚ] ratHomology (X ⊕ Y) n := by
  have hU : IsOpen (Set.range (Sum.inl : X → X ⊕ Y)) := IsOpenEmbedding.inl.isOpen_range
  have hV : IsOpen (Set.range (Sum.inr : Y → X ⊕ Y)) := IsOpenEmbedding.inr.isOpen_range
  have hUV : Set.range (Sum.inl : X → X ⊕ Y) ∪ Set.range (Sum.inr : Y → X ⊕ Y) = Set.univ := by
    ext z; cases z <;> simp
  have hd : Disjoint (Set.range (Sum.inl : X → X ⊕ Y)) (Set.range (Sum.inr : Y → X ⊕ Y)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    cases h
  exact (LinearEquiv.prodCongr
    (ratHomologyEquivOfHomeomorph IsOpenEmbedding.inl.isEmbedding.toHomeomorph n)
    (ratHomologyEquivOfHomeomorph IsOpenEmbedding.inr.isEmbedding.toHomeomorph n)).trans
    (ratHomologyEquivDisjointCover hU hV hUV hd n)

theorem finite_ratHomology_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (hX : Module.Finite ℚ (ratHomology X n)) (hY : Module.Finite ℚ (ratHomology Y n)) :
    Module.Finite ℚ (ratHomology (X ⊕ Y) n) :=
  Module.Finite.equiv (ratHomologyEquivSum X Y n)

theorem isZero_ratHomology_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (hX : Limits.IsZero (ratHomology X n)) (hY : Limits.IsZero (ratHomology Y n)) :
    Limits.IsZero (ratHomology (X ⊕ Y) n) := by
  rw [ModuleCat.isZero_iff_subsingleton] at hX hY ⊢
  exact (ratHomologyEquivSum X Y n).toEquiv.subsingleton_congr.mp inferInstance

/-- `eulerChar4` is additive over topological sums. -/
theorem eulerChar4_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hfinX : ∀ i < 5, Module.Finite ℚ (ratHomology X i))
    (hfinY : ∀ i < 5, Module.Finite ℚ (ratHomology Y i)) :
    eulerChar4 (X ⊕ Y) = eulerChar4 X + eulerChar4 Y := by
  unfold eulerChar4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < 5 := Finset.mem_range.mp hi
  have := hfinX i hi'
  have := hfinY i hi'
  have hr : Module.finrank ℚ (ratHomology (X ⊕ Y) i) =
      Module.finrank ℚ (ratHomology X i) + Module.finrank ℚ (ratHomology Y i) := by
    rw [← (ratHomologyEquivSum X Y i).finrank_eq, Module.finrank_prod]
  rw [hr, Nat.cast_add, mul_add]

/-- Homeomorphism `Bool × Y ≃ₜ Y ⊕ Y`. -/
def boolProdHomeomorphSum (Y : Type) [TopologicalSpace Y] : Bool × Y ≃ₜ Y ⊕ Y where
  toFun p := if p.1 then Sum.inr p.2 else Sum.inl p.2
  invFun s := s.elim (fun y ↦ (false, y)) (fun y ↦ (true, y))
  left_inv p := by rcases p with ⟨b, y⟩; cases b <;> rfl
  right_inv s := by cases s <;> rfl
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨b, y⟩
    have hopen : IsOpen ({b} ×ˢ (Set.univ : Set Y)) :=
      (isOpen_discrete _).prod isOpen_univ
    have hnhds : ({b} ×ˢ (Set.univ : Set Y)) ∈ nhds (b, y) :=
      hopen.mem_nhds ⟨rfl, trivial⟩
    have hcont : ContinuousOn (fun p : Bool × Y ↦ if p.1 then Sum.inr p.2 else Sum.inl p.2)
        ({b} ×ˢ Set.univ) := by
      cases b
      · exact continuous_inl.comp continuous_snd |>.continuousOn.congr fun p hp ↦ by
          have hb : p.1 = false := hp.1
          simp [hb]
      · exact continuous_inr.comp continuous_snd |>.continuousOn.congr fun p hp ↦ by
          have hb : p.1 = true := hp.1
          simp [hb]
    exact hcont.continuousAt hnhds
  continuous_invFun := by
    exact Continuous.sumElim (continuous_const.prodMk continuous_id)
      (continuous_const.prodMk continuous_id)

theorem eulerChar4_boolProd {Y : Type} [TopologicalSpace Y]
    (hfin : ∀ i < 5, Module.Finite ℚ (ratHomology Y i)) :
    eulerChar4 (Bool × Y) = eulerChar4 Y + eulerChar4 Y :=
  (eulerChar4_eq_of_homeomorph (boolProdHomeomorphSum Y)).trans (eulerChar4_sum hfin hfin)

/-- Homeomorphism identifying an open subset `s ⊆ t` as a subtype of `t`. -/
private def subtypePreimageHomeomorph {X : Type} [TopologicalSpace X] {s t : Set X}
    (hst : s ⊆ t) : ↥((Subtype.val : t → X) ⁻¹' s) ≃ₜ ↥s :=
  IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by rwa [Subtype.range_coe])

/-- Disjoint union of two open subsets of `X` has additive `eulerChar4`. -/
theorem eulerChar4_disjoint_union {X : Type} [TopologicalSpace X] {s t : Set X}
    (hs : IsOpen s) (ht : IsOpen t) (hd : Disjoint s t)
    (hfins : ∀ i < 5, Module.Finite ℚ (ratHomology ↥s i))
    (hfint : ∀ i < 5, Module.Finite ℚ (ratHomology ↥t i)) :
    eulerChar4 ↥(s ∪ t) = eulerChar4 ↥s + eulerChar4 ↥t := by
  let S : Set ↥(s ∪ t) := Subtype.val ⁻¹' s
  let T : Set ↥(s ∪ t) := Subtype.val ⁻¹' t
  have hS : IsOpen S := hs.preimage continuous_subtypeVal
  have hT : IsOpen T := ht.preimage continuous_subtypeVal
  have hST : S ∪ T = Set.univ := eq_univ_of_forall fun x ↦ x.property
  have hd' : Disjoint S T := hd.preimage Subtype.val
  have eS : ↥S ≃ₜ ↥s := subtypePreimageHomeomorph subset_union_left
  have eT : ↥T ≃ₜ ↥t := subtypePreimageHomeomorph subset_union_right
  have hfinS : ∀ i < 5, Module.Finite ℚ (ratHomology ↥S i) := fun i hi ↦
    finite_ratHomology_of_homeomorph eS.symm (hfins i hi)
  have hfinT : ∀ i < 5, Module.Finite ℚ (ratHomology ↥T i) := fun i hi ↦
    finite_ratHomology_of_homeomorph eT.symm (hfint i hi)
  rw [eulerChar4_disjointCover hS hT hST hd' hfinS hfinT,
    eulerChar4_eq_of_homeomorph eS, eulerChar4_eq_of_homeomorph eT]

/-- Homology properties transfer across a disjoint union of two open subsets. -/
theorem finite_ratHomology_disjoint_union {X : Type} [TopologicalSpace X] {s t : Set X}
    (hs : IsOpen s) (ht : IsOpen t) (hd : Disjoint s t) {n : ℕ}
    (hfins : Module.Finite ℚ (ratHomology ↥s n))
    (hfint : Module.Finite ℚ (ratHomology ↥t n)) :
    Module.Finite ℚ (ratHomology ↥(s ∪ t) n) := by
  let S : Set ↥(s ∪ t) := Subtype.val ⁻¹' s
  let T : Set ↥(s ∪ t) := Subtype.val ⁻¹' t
  exact finite_ratHomology_disjointCover (hs.preimage continuous_subtypeVal)
    (ht.preimage continuous_subtypeVal) (eq_univ_of_forall fun x ↦ x.property)
    (hd.preimage Subtype.val)
    (finite_ratHomology_of_homeomorph (subtypePreimageHomeomorph subset_union_left).symm hfins)
    (finite_ratHomology_of_homeomorph (subtypePreimageHomeomorph subset_union_right).symm hfint)

theorem isZero_ratHomology_disjoint_union {X : Type} [TopologicalSpace X] {s t : Set X}
    (hs : IsOpen s) (ht : IsOpen t) (hd : Disjoint s t) {n : ℕ}
    (hzs : Limits.IsZero (ratHomology ↥s n))
    (hzt : Limits.IsZero (ratHomology ↥t n)) :
    Limits.IsZero (ratHomology ↥(s ∪ t) n) := by
  let S : Set ↥(s ∪ t) := Subtype.val ⁻¹' s
  let T : Set ↥(s ∪ t) := Subtype.val ⁻¹' t
  exact isZero_ratHomology_disjointCover (hs.preimage continuous_subtypeVal)
    (ht.preimage continuous_subtypeVal) (eq_univ_of_forall fun x ↦ x.property)
    (hd.preimage Subtype.val)
    (isZero_ratHomology_of_homeomorph (subtypePreimageHomeomorph subset_union_left).symm hzs)
    (isZero_ratHomology_of_homeomorph (subtypePreimageHomeomorph subset_union_right).symm hzt)

/-- Finite pairwise disjoint unions of open subsets preserve finiteness, vanishing, and add
`eulerChar4`. -/
theorem eulerChar4_finite_disjointUnion {X ι : Type} [TopologicalSpace X] [Fintype ι]
    (s : ι → Set X) (ho : ∀ i, IsOpen (s i))
    (hd : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (hfin : ∀ j, ∀ i < 5, Module.Finite ℚ (ratHomology ↥(s j) i)) :
    (∀ i < 5, Module.Finite ℚ (ratHomology ↥(⋃ j, s j) i)) ∧
      eulerChar4 ↥(⋃ j, s j) = ∑ j, eulerChar4 ↥(s j) := by
  classical
  have hF (F : Finset ι) :
      (∀ i < 5, Module.Finite ℚ (ratHomology ↥(⋃ j ∈ (F : Set ι), s j) i)) ∧
        eulerChar4 ↥(⋃ j ∈ (F : Set ι), s j) = ∑ j ∈ F, eulerChar4 ↥(s j) := by
    induction F using Finset.induction_on with
    | empty =>
      have hempty : (⋃ j ∈ ((∅ : Finset ι) : Set ι), s j) = ∅ := by simp
      refine ⟨fun i _ ↦ ?_, ?_⟩
      · rw [hempty]; exact finite_ratHomology_empty _ i
      · rw [hempty, Finset.sum_empty]; exact eulerChar4_empty _
    | @insert a F ha ih =>
      have hopenF : IsOpen (⋃ j ∈ (F : Set ι), s j) :=
        isOpen_biUnion fun j _ ↦ ho j
      have hdisj : Disjoint (s a) (⋃ j ∈ (F : Set ι), s j) := by
        rw [disjoint_iUnion_right]
        intro j
        rw [disjoint_iUnion_right]
        intro hj
        exact hd fun h ↦ ha (h ▸ hj)
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
      refine ⟨fun i hi ↦ finite_ratHomology_disjoint_union (ho a) hopenF hdisj (hfin a i hi)
          (ih.1 i hi), ?_⟩
      rw [eulerChar4_disjoint_union (ho a) hopenF hdisj (hfin a) ih.1, ih.2]
  have heq : (⋃ j ∈ ((Finset.univ : Finset ι) : Set ι), s j) = ⋃ j, s j := by
    ext x; simp
  have e : ↥(⋃ j ∈ ((Finset.univ : Finset ι) : Set ι), s j) ≃ₜ ↥(⋃ j, s j) :=
    Homeomorph.setCongr heq
  refine ⟨fun i hi ↦ finite_ratHomology_of_homeomorph e ((hF Finset.univ).1 i hi), ?_⟩
  rw [← eulerChar4_eq_of_homeomorph e, (hF Finset.univ).2]

theorem isZero_ratHomology_finite_disjointUnion {X ι : Type} [TopologicalSpace X] [Finite ι]
    (s : ι → Set X) (ho : ∀ i, IsOpen (s i))
    (hd : Pairwise fun i j ↦ Disjoint (s i) (s j)) {n : ℕ}
    (hz : ∀ j, Limits.IsZero (ratHomology ↥(s j) n)) :
    Limits.IsZero (ratHomology ↥(⋃ j, s j) n) := by
  classical
  let _ := Fintype.ofFinite ι
  have hF (F : Finset ι) : Limits.IsZero (ratHomology ↥(⋃ j ∈ (F : Set ι), s j) n) := by
    induction F using Finset.induction_on with
    | empty =>
      have hempty : (⋃ j ∈ ((∅ : Finset ι) : Set ι), s j) = ∅ := by simp
      rw [hempty]
      exact ratHomology_empty_isZero _ n
    | @insert a F ha ih =>
      have hopenF : IsOpen (⋃ j ∈ (F : Set ι), s j) := isOpen_biUnion fun j _ ↦ ho j
      have hdisj : Disjoint (s a) (⋃ j ∈ (F : Set ι), s j) := by
        rw [disjoint_iUnion_right]
        intro j
        rw [disjoint_iUnion_right]
        intro hj
        exact hd fun h ↦ ha (h ▸ hj)
      rw [Finset.coe_insert, Set.biUnion_insert]
      exact isZero_ratHomology_disjoint_union (ho a) hopenF hdisj (hz a) ih
  have heq : (⋃ j ∈ ((Finset.univ : Finset ι) : Set ι), s j) = ⋃ j, s j := by ext x; simp
  exact isZero_ratHomology_of_homeomorph (Homeomorph.setCongr heq) (hF Finset.univ)

/-! ### Section 2: Short exact sequences and Mayer–Vietoris additivity for `eulerChar4` -/

/-- The alternating sum of homology dimensions through degree `N` for a chain complex over `k`. -/
def partialEulerSum {k : Type*} [Field k] (C : SingularChains.ChainComplex k) (N : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * (Module.finrank k (C.H i) : ℤ)

/-- If `X → Y → Z` is exact over a field `k` and `X, Z` are finite-dimensional, so is `Y`. -/
theorem finite_of_exact {k : Type*} [Field k] {X Y Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    {f : X →ₗ[k] Y} {g : Y →ₗ[k] Z} (hex : Function.Exact f g)
    (hX : Module.Finite k X) (hZ : Module.Finite k Z) : Module.Finite k Y := by
  rw [LinearMap.exact_iff] at hex
  have : Module.Finite k (LinearMap.ker g) := by
    rw [hex]
    infer_instance
  have : Module.Finite k (Y ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- If `X → Y → Z` is exact and `X, Z` are subsingletons, so is `Y`. -/
theorem subsingleton_of_exact {k : Type*} [Field k] {X Y Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    {f : X →ₗ[k] Y} {g : Y →ₗ[k] Z} (hex : Function.Exact f g)
    (hX : Subsingleton X) (hZ : Subsingleton Z) : Subsingleton Y := by
  refine ⟨fun y₁ y₂ ↦ ?_⟩
  suffices ∀ y : Y, y = 0 by rw [this y₁, this y₂]
  intro y
  have hy : g y = 0 := Subsingleton.elim _ _
  obtain ⟨x, rfl⟩ := (hex y).mp hy
  rw [Subsingleton.elim x 0, map_zero]

/-- **Alternating-sum rank-nullity** for any short exact sequence of chain complexes over a field:
`χ_N(A) + χ_N(C) = χ_N(B) + (-1)^N * dim(im(δ_N : H_{N+1}(C) → H_N(A)))`. -/
theorem partialEulerSum_shortExact {k : Type*} [Field k]
    {A B C : SingularChains.ChainComplex k}
    {f : SingularChains.ChainMap A B} {g : SingularChains.ChainMap B C}
    (s : SingularChains.ShortExact f g) (N : ℕ)
    (hA : ∀ i ≤ N, Module.Finite k (A.H i))
    (hB : ∀ i ≤ N, Module.Finite k (B.H i))
    (hC : ∀ i ≤ N, Module.Finite k (C.H i)) :
    partialEulerSum A N + partialEulerSum C N =
      partialEulerSum B N +
        (-1 : ℤ) ^ N * (Module.finrank k (LinearMap.range (s.connectingMap N)) : ℤ) := by
  induction N with
  | zero =>
    have := hA 0 le_rfl
    have := hB 0 le_rfl
    have := hC 0 le_rfl
    have hrankA0 : Module.finrank k (A.H 0) =
        Module.finrank k (LinearMap.range (f.homologyMap 0)) +
          Module.finrank k (LinearMap.range (s.connectingMap 0)) := by
      rw [← LinearMap.finrank_range_add_finrank_ker (f.homologyMap 0),
        LinearMap.exact_iff.mp (s.exact_left 0)]
    have hrankB0 : Module.finrank k (B.H 0) =
        Module.finrank k (LinearMap.range (f.homologyMap 0)) +
          Module.finrank k (LinearMap.range (g.homologyMap 0)) := by
      rw [← LinearMap.finrank_range_add_finrank_ker (g.homologyMap 0),
        LinearMap.exact_iff.mp (s.exact_middle 0), add_comm]
    have hrankC0 : Module.finrank k (C.H 0) =
        Module.finrank k (LinearMap.range (g.homologyMap 0)) := by
      rw [LinearMap.range_eq_top.mpr s.surjective_zero, finrank_top]
    simp only [partialEulerSum, Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul,
      hrankA0, hrankB0, hrankC0]
    push_cast
    ring
  | succ n ih =>
    have ih' := ih (fun i hi ↦ hA i (hi.trans (Nat.le_succ n)))
      (fun i hi ↦ hB i (hi.trans (Nat.le_succ n)))
      (fun i hi ↦ hC i (hi.trans (Nat.le_succ n)))
    have := hA (n + 1) le_rfl
    have := hB (n + 1) le_rfl
    have := hC (n + 1) le_rfl
    have hrankAs : Module.finrank k (A.H (n + 1)) =
        Module.finrank k (LinearMap.range (f.homologyMap (n + 1))) +
          Module.finrank k (LinearMap.range (s.connectingMap (n + 1))) := by
      rw [← LinearMap.finrank_range_add_finrank_ker (f.homologyMap (n + 1)),
        LinearMap.exact_iff.mp (s.exact_left (n + 1))]
    have hrankBs : Module.finrank k (B.H (n + 1)) =
        Module.finrank k (LinearMap.range (f.homologyMap (n + 1))) +
          Module.finrank k (LinearMap.range (g.homologyMap (n + 1))) := by
      rw [← LinearMap.finrank_range_add_finrank_ker (g.homologyMap (n + 1)),
        LinearMap.exact_iff.mp (s.exact_middle (n + 1)), add_comm]
    have hrankCs : Module.finrank k (C.H (n + 1)) =
        Module.finrank k (LinearMap.range (s.connectingMap n)) +
          Module.finrank k (LinearMap.range (g.homologyMap (n + 1))) := by
      rw [← LinearMap.finrank_range_add_finrank_ker (s.connectingMap n),
        LinearMap.exact_iff.mp (s.exact_right n)]
    have hstepA : partialEulerSum A (n + 1) =
        partialEulerSum A n + (-1 : ℤ) ^ (n + 1) * (Module.finrank k (A.H (n + 1)) : ℤ) := by
      simp only [partialEulerSum, Finset.sum_range_succ]
    have hstepB : partialEulerSum B (n + 1) =
        partialEulerSum B n + (-1 : ℤ) ^ (n + 1) * (Module.finrank k (B.H (n + 1)) : ℤ) := by
      simp only [partialEulerSum, Finset.sum_range_succ]
    have hstepC : partialEulerSum C (n + 1) =
        partialEulerSum C n + (-1 : ℤ) ^ (n + 1) * (Module.finrank k (C.H (n + 1)) : ℤ) := by
      simp only [partialEulerSum, Finset.sum_range_succ]
    have hpow : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by rw [pow_succ]; ring
    rw [hstepA, hstepC, hstepB, hrankAs, hrankBs, hrankCs, hpow]
    push_cast
    linarith [ih']

/-- In a short exact sequence of chain complexes, finiteness of `A` and `B` through degree `N`
forces finiteness of `C` through degree `N`. -/
theorem finite_right_of_shortExact {k : Type*} [Field k]
    {A B C : SingularChains.ChainComplex k}
    {f : SingularChains.ChainMap A B} {g : SingularChains.ChainMap B C}
    (s : SingularChains.ShortExact f g) {N : ℕ}
    (hA : ∀ i ≤ N, Module.Finite k (A.H i))
    (hB : ∀ i ≤ N, Module.Finite k (B.H i)) :
    ∀ i ≤ N, Module.Finite k (C.H i) := by
  intro i hi
  cases i with
  | zero =>
    have := hB 0 (Nat.zero_le N)
    exact Module.Finite.of_surjective (g.homologyMap 0) s.surjective_zero
  | succ n =>
    exact finite_of_exact (s.exact_right n) (hB (n + 1) hi) (hA n (Nat.le_of_succ_le hi))

/-- In a short exact sequence of chain complexes, finiteness of `B` through `N` and `C` through
`N + 1` forces finiteness of `A` through `N`. -/
theorem finite_left_of_shortExact {k : Type*} [Field k]
    {A B C : SingularChains.ChainComplex k}
    {f : SingularChains.ChainMap A B} {g : SingularChains.ChainMap B C}
    (s : SingularChains.ShortExact f g) {N : ℕ}
    (hB : ∀ i ≤ N, Module.Finite k (B.H i))
    (hC : ∀ i ≤ N + 1, Module.Finite k (C.H i)) :
    ∀ i ≤ N, Module.Finite k (A.H i) := by
  intro i hi
  exact finite_of_exact (s.exact_left i) (hC (i + 1) (Nat.succ_le_succ hi)) (hB i hi)

/-! #### Equivalences identifying the Mayer–Vietoris short exact sequence with `ratHomology` -/

private def mvInterEquiv {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    ((SingularChains.Chains.subcomplexOf ℚ U ⊓ SingularChains.Chains.subcomplexOf ℚ V :
      SingularChains.Subcomplex (SingularChains.singularComplex ℚ X)).complex.H n) ≃ₗ[ℚ]
      ratHomology ↥(U ∩ V) n :=
  ((SingularChains.Excision.intersectionChainMap ℚ U V).homologyEquiv
      (SingularChains.Excision.quasi_merge ℚ U V) n).symm.trans <|
    (SingularChains.Excision.homologyEquiv_subspace ℚ (U := U ∩ V) n).symm.trans
      (HomotopySphere.singularHomologyEquiv ℚ ↥(U ∩ V) n).symm

private def mvProdEquiv {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (SingularChains.DirectSum.prodComplex
      (SingularChains.Chains.subcomplexOf ℚ U).complex
      (SingularChains.Chains.subcomplexOf ℚ V).complex).H n ≃ₗ[ℚ]
      (ratHomology ↥U n × ratHomology ↥V n) :=
  (SingularChains.DirectSum.homologyProdEquiv _ _ n).trans <|
    LinearEquiv.prodCongr
      ((SingularChains.Excision.homologyEquiv_subspace ℚ (U := U) n).symm.trans
        (HomotopySphere.singularHomologyEquiv ℚ ↥U n).symm)
      ((SingularChains.Excision.homologyEquiv_subspace ℚ (U := V) n).symm.trans
        (HomotopySphere.singularHomologyEquiv ℚ ↥V n).symm)

private def mvUnionEquiv {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    ((SingularChains.Chains.subcomplexOf ℚ U ⊔ SingularChains.Chains.subcomplexOf ℚ V :
      SingularChains.Subcomplex (SingularChains.singularComplex ℚ X)).complex.H n) ≃ₗ[ℚ]
      ratHomology X n :=
  (SingularChains.Excision.smallChainEquiv ℚ hU hV hUV n).trans
    (HomotopySphere.singularHomologyEquiv ℚ X n).symm

/-- Finiteness of `ratHomology` on `U`, `V`, and `U ∩ V` through degree `N` implies finiteness
on `X` through degree `N`. -/
theorem mayerVietoris_finite_of_pieces {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {N : ℕ}
    (hfinU : ∀ i ≤ N, Module.Finite ℚ (ratHomology ↥U i))
    (hfinV : ∀ i ≤ N, Module.Finite ℚ (ratHomology ↥V i))
    (hfinUV : ∀ i ≤ N, Module.Finite ℚ (ratHomology ↥(U ∩ V) i)) :
    ∀ i ≤ N, Module.Finite ℚ (ratHomology X i) := by
  let s := SingularChains.Subcomplex.shortExact_union
    (SingularChains.Chains.subcomplexOf ℚ U) (SingularChains.Chains.subcomplexOf ℚ V)
  have hA : ∀ i ≤ N, Module.Finite ℚ
      ((SingularChains.Chains.subcomplexOf ℚ U ⊓
        SingularChains.Chains.subcomplexOf ℚ V).complex.H i) :=
    fun i hi ↦ by
      have := hfinUV i hi
      exact Module.Finite.equiv (mvInterEquiv U V i).symm
  have hB : ∀ i ≤ N, Module.Finite ℚ
      ((SingularChains.DirectSum.prodComplex
        (SingularChains.Chains.subcomplexOf ℚ U).complex
        (SingularChains.Chains.subcomplexOf ℚ V).complex).H i) := fun i hi ↦ by
    have := hfinU i hi
    have := hfinV i hi
    exact Module.Finite.equiv (mvProdEquiv U V i).symm
  have hC := finite_right_of_shortExact s hA hB
  exact fun i hi ↦ by
    have := hC i hi
    exact Module.Finite.equiv (mvUnionEquiv hU hV hUV i)

/-- Finiteness of `ratHomology` on `U`, `V` through `N` and on `X` through `N + 1` implies
finiteness on `U ∩ V` through `N`. -/
theorem mayerVietoris_finite_inter {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {N : ℕ}
    (hfinU : ∀ i ≤ N, Module.Finite ℚ (ratHomology ↥U i))
    (hfinV : ∀ i ≤ N, Module.Finite ℚ (ratHomology ↥V i))
    (hfinX : ∀ i ≤ N + 1, Module.Finite ℚ (ratHomology X i)) :
    ∀ i ≤ N, Module.Finite ℚ (ratHomology ↥(U ∩ V) i) := by
  let s := SingularChains.Subcomplex.shortExact_union
    (SingularChains.Chains.subcomplexOf ℚ U) (SingularChains.Chains.subcomplexOf ℚ V)
  have hB : ∀ i ≤ N, Module.Finite ℚ
      ((SingularChains.DirectSum.prodComplex
        (SingularChains.Chains.subcomplexOf ℚ U).complex
        (SingularChains.Chains.subcomplexOf ℚ V).complex).H i) := fun i hi ↦ by
    have := hfinU i hi
    have := hfinV i hi
    exact Module.Finite.equiv (mvProdEquiv U V i).symm
  have hC : ∀ i ≤ N + 1, Module.Finite ℚ
      ((SingularChains.Chains.subcomplexOf ℚ U ⊔
        SingularChains.Chains.subcomplexOf ℚ V).complex.H i) :=
    fun i hi ↦ by
      have := hfinX i hi
      exact Module.Finite.equiv (mvUnionEquiv hU hV hUV i).symm
  have hA := finite_left_of_shortExact s hB hC
  exact fun i hi ↦ by
    have := hA i hi
    exact Module.Finite.equiv (mvInterEquiv U V i)

/-- Vanishing transfer in Mayer–Vietoris: if `H_{n+1}(U) = H_{n+1}(V) = H_n(U ∩ V) = 0`, then
`H_{n+1}(X) = 0`. -/
theorem mayerVietoris_isZero_of_pieces {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (hzU : Limits.IsZero (ratHomology ↥U (n + 1)))
    (hzV : Limits.IsZero (ratHomology ↥V (n + 1)))
    (hzUV : Limits.IsZero (ratHomology ↥(U ∩ V) n)) :
    Limits.IsZero (ratHomology X (n + 1)) := by
  let s := SingularChains.Subcomplex.shortExact_union
    (SingularChains.Chains.subcomplexOf ℚ U) (SingularChains.Chains.subcomplexOf ℚ V)
  rw [ModuleCat.isZero_iff_subsingleton] at hzU hzV hzUV ⊢
  have : Subsingleton (ratHomology ↥U (n + 1) × ratHomology ↥V (n + 1)) := inferInstance
  have hB := (mvProdEquiv U V (n + 1)).symm.toEquiv.subsingleton_congr.mp inferInstance
  have hA := (mvInterEquiv U V n).symm.toEquiv.subsingleton_congr.mp hzUV
  have hC := subsingleton_of_exact (s.exact_right n) hB hA
  exact (mvUnionEquiv hU hV hUV (n + 1)).toEquiv.subsingleton_congr.mp hC

/-- Vanishing transfer to the overlap: if `H_{n+1}(X) = H_n(U) = H_n(V) = 0`, then
`H_n(U ∩ V) = 0`. -/
theorem mayerVietoris_isZero_inter {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (hzX : Limits.IsZero (ratHomology X (n + 1)))
    (hzU : Limits.IsZero (ratHomology ↥U n))
    (hzV : Limits.IsZero (ratHomology ↥V n)) :
    Limits.IsZero (ratHomology ↥(U ∩ V) n) := by
  let s := SingularChains.Subcomplex.shortExact_union
    (SingularChains.Chains.subcomplexOf ℚ U) (SingularChains.Chains.subcomplexOf ℚ V)
  rw [ModuleCat.isZero_iff_subsingleton] at hzX hzU hzV ⊢
  have : Subsingleton (ratHomology ↥U n × ratHomology ↥V n) := inferInstance
  have hC := (mvUnionEquiv hU hV hUV (n + 1)).symm.toEquiv.subsingleton_congr.mp hzX
  have hB := (mvProdEquiv U V n).symm.toEquiv.subsingleton_congr.mp inferInstance
  have hA := subsingleton_of_exact (s.exact_left n) hC hB
  exact (mvInterEquiv U V n).toEquiv.subsingleton_congr.mp hA

/-- Core Mayer–Vietoris formula for `eulerChar4` with explicit degree-4 connecting-map defect. -/
private theorem eulerChar4_mayerVietoris_aux {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hfinU : ∀ i < 5, Module.Finite ℚ (ratHomology ↥U i))
    (hfinV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥V i))
    (hfinUV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(U ∩ V) i))
    (hzero : Limits.IsZero (ratHomology X 5) ∨ Limits.IsZero (ratHomology ↥(U ∩ V) 4)) :
    eulerChar4 X + eulerChar4 ↥(U ∩ V) = eulerChar4 ↥U + eulerChar4 ↥V := by
  let A := (SingularChains.Chains.subcomplexOf ℚ U ⊓ SingularChains.Chains.subcomplexOf ℚ V).complex
  let B := SingularChains.DirectSum.prodComplex
    (SingularChains.Chains.subcomplexOf ℚ U).complex
    (SingularChains.Chains.subcomplexOf ℚ V).complex
  let C := (SingularChains.Chains.subcomplexOf ℚ U ⊔ SingularChains.Chains.subcomplexOf ℚ V).complex
  let s := SingularChains.Subcomplex.shortExact_union
    (SingularChains.Chains.subcomplexOf ℚ U) (SingularChains.Chains.subcomplexOf ℚ V)
  have hfinX : ∀ i ≤ 4, Module.Finite ℚ (ratHomology X i) :=
    mayerVietoris_finite_of_pieces (N := 4) hU hV hUV (fun i hi ↦ hfinU i (by omega))
      (fun i hi ↦ hfinV i (by omega)) (fun i hi ↦ hfinUV i (by omega))
  have hA : ∀ i ≤ 4, Module.Finite ℚ (A.H i) :=
    fun i hi ↦ by
      have := hfinUV i (by omega)
      exact Module.Finite.equiv (mvInterEquiv U V i).symm
  have hB : ∀ i ≤ 4, Module.Finite ℚ (B.H i) := fun i hi ↦ by
    have := hfinU i (by omega)
    have := hfinV i (by omega)
    exact Module.Finite.equiv (mvProdEquiv U V i).symm
  have hC : ∀ i ≤ 4, Module.Finite ℚ (C.H i) :=
    fun i hi ↦ by
      have := hfinX i hi
      exact Module.Finite.equiv (mvUnionEquiv hU hV hUV i).symm
  have hsum := partialEulerSum_shortExact s 4 hA hB hC
  have hdef : Module.finrank ℚ (LinearMap.range (s.connectingMap 4)) = 0 := by
    have hsub : Subsingleton (LinearMap.range (s.connectingMap 4)) := by
      rcases hzero with hX5 | hUV4
      · rw [ModuleCat.isZero_iff_subsingleton] at hX5
        have : Subsingleton (C.H 5) :=
          (mvUnionEquiv hU hV hUV 5).symm.toEquiv.subsingleton_congr.mp hX5
        refine ⟨fun ⟨a, x, hx⟩ ⟨b, y, hy⟩ ↦ Subtype.ext ?_⟩
        dsimp only
        rw [← hx, ← hy, Subsingleton.elim x y]
      · rw [ModuleCat.isZero_iff_subsingleton] at hUV4
        have : Subsingleton (A.H 4) :=
          (mvInterEquiv U V 4).symm.toEquiv.subsingleton_congr.mp hUV4
        infer_instance
    exact Module.finrank_zero_of_subsingleton
  have hAeq : partialEulerSum A 4 = eulerChar4 ↥(U ∩ V) := by
    unfold partialEulerSum eulerChar4
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(mvInterEquiv U V i).finrank_eq]
  have hCeq : partialEulerSum C 4 = eulerChar4 X := by
    unfold partialEulerSum eulerChar4
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(mvUnionEquiv hU hV hUV i).finrank_eq]
  have hBeq : partialEulerSum B 4 = eulerChar4 ↥U + eulerChar4 ↥V := by
    unfold partialEulerSum eulerChar4
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < 5 := Finset.mem_range.mp hi
    have := hfinU i hi'
    have := hfinV i hi'
    have hr : Module.finrank ℚ (B.H i) =
        Module.finrank ℚ (ratHomology ↥U i) + Module.finrank ℚ (ratHomology ↥V i) := by
      rw [(mvProdEquiv U V i).finrank_eq, Module.finrank_prod]
    rw [hr, Nat.cast_add, mul_add]
  rw [hAeq, hCeq, hBeq, hdef, Nat.cast_zero, mul_zero, add_zero] at hsum
  linarith

/-- **Mayer–Vietoris additivity for `eulerChar4`** (when `H₅(X; ℚ) = 0`): for any space `X`
covered by open sets `U, V` with finite-dimensional `ratHomology` in degrees `< 5` and
`H₅(X; ℚ) = 0`, `eulerChar4 X + eulerChar4 ↥(U ∩ V) = eulerChar4 ↥U + eulerChar4 ↥V`. -/
theorem eulerChar4_mayerVietoris {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hfinU : ∀ i < 5, Module.Finite ℚ (ratHomology ↥U i))
    (hfinV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥V i))
    (hfinUV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(U ∩ V) i))
    (hX5 : Limits.IsZero (ratHomology X 5)) :
    eulerChar4 X + eulerChar4 ↥(U ∩ V) = eulerChar4 ↥U + eulerChar4 ↥V :=
  eulerChar4_mayerVietoris_aux hU hV hUV hfinU hfinV hfinUV (Or.inl hX5)

/-- **Mayer–Vietoris additivity for `eulerChar4`** (when `H₄(U ∩ V; ℚ) = 0`): the degree-4
connecting homomorphism `H₅(X) → H₄(U ∩ V)` automatically vanishes, requiring no condition on
`H₅(X)`. -/
theorem eulerChar4_mayerVietoris_of_inter_four {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hfinU : ∀ i < 5, Module.Finite ℚ (ratHomology ↥U i))
    (hfinV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥V i))
    (hfinUV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(U ∩ V) i))
    (hUV4 : Limits.IsZero (ratHomology ↥(U ∩ V) 4)) :
    eulerChar4 X + eulerChar4 ↥(U ∩ V) = eulerChar4 ↥U + eulerChar4 ↥V :=
  eulerChar4_mayerVietoris_aux hU hV hUV hfinU hfinV hfinUV (Or.inr hUV4)

/-- Mayer–Vietoris additivity when `ratHomology X` vanishes above degree `4`. -/
theorem eulerChar4_mayerVietoris_of_vanishes_gt_four {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hfinU : ∀ i < 5, Module.Finite ℚ (ratHomology ↥U i))
    (hfinV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥V i))
    (hfinUV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(U ∩ V) i))
    (hvan : ∀ i > 4, Limits.IsZero (ratHomology X i)) :
    eulerChar4 X + eulerChar4 ↥(U ∩ V) = eulerChar4 ↥U + eulerChar4 ↥V :=
  eulerChar4_mayerVietoris hU hV hUV hfinU hfinV hfinUV (hvan 5 (by omega))

/-- Mayer–Vietoris additivity for any closed smooth four-manifold `X` (where `H₅(X; ℚ) = 0`
automatically by `ratHomology_finite`). -/
theorem eulerChar4_mayerVietoris_closedSmooth4 (X : ClosedSmooth4) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hfinU : ∀ i < 5, Module.Finite ℚ (ratHomology ↥U i))
    (hfinV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥V i))
    (hfinUV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(U ∩ V) i)) :
    eulerChar4 X + eulerChar4 ↥(U ∩ V) = eulerChar4 ↥U + eulerChar4 ↥V :=
  eulerChar4_mayerVietoris hU hV hUV hfinU hfinV hfinUV ((ratHomology_finite X 5).2 (by omega))

/-- Mayer–Vietoris additivity for an open gluing `OpenGlue g` when `H₄(g.source; ℚ) = 0`. -/
theorem eulerChar4_openGlue_of_source_four {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (g : OpenPartialHomeomorph M N)
    (hfinM : ∀ i < 5, Module.Finite ℚ (ratHomology M i))
    (hfinN : ∀ i < 5, Module.Finite ℚ (ratHomology N i))
    (hfinS : ∀ i < 5, Module.Finite ℚ (ratHomology ↥g.source i))
    (hS4 : Limits.IsZero (ratHomology ↥g.source 4)) :
    (∀ i < 5, Module.Finite ℚ (ratHomology (OpenGlue g) i)) ∧
      eulerChar4 (OpenGlue g) + eulerChar4 ↥g.source = eulerChar4 M + eulerChar4 N := by
  let U : Set (OpenGlue g) := Set.range (OpenGlue.inl g)
  let V : Set (OpenGlue g) := Set.range (OpenGlue.inr g)
  have hU : IsOpen U := OpenGlue.isOpenEmbedding_inl.isOpen_range
  have hV : IsOpen V := OpenGlue.isOpenEmbedding_inr.isOpen_range
  have hUV : U ∪ V = Set.univ := OpenGlue.range_inl_union_range_inr
  let eU : M ≃ₜ ↥U := OpenGlue.isOpenEmbedding_inl.isEmbedding.toHomeomorph
  let eV : N ≃ₜ ↥V := OpenGlue.isOpenEmbedding_inr.isEmbedding.toHomeomorph
  let eS : ↥g.source ≃ₜ ↥(U ∩ V) :=
    (OpenGlue.isOpenEmbedding_inl.isEmbedding.homeomorphImage g.source).trans
      (Homeomorph.setCongr OpenGlue.range_inl_inter_range_inr.symm)
  have hfinU : ∀ i < 5, Module.Finite ℚ (ratHomology ↥U i) :=
    fun i hi ↦ finite_ratHomology_of_homeomorph eU (hfinM i hi)
  have hfinV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥V i) :=
    fun i hi ↦ finite_ratHomology_of_homeomorph eV (hfinN i hi)
  have hfinUV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(U ∩ V) i) :=
    fun i hi ↦ finite_ratHomology_of_homeomorph eS (hfinS i hi)
  have hUV4 : Limits.IsZero (ratHomology ↥(U ∩ V) 4) :=
    isZero_ratHomology_of_homeomorph eS hS4
  refine ⟨fun i hi ↦ mayerVietoris_finite_of_pieces (N := 4) hU hV hUV
    (fun j hj ↦ hfinU j (by omega)) (fun j hj ↦ hfinV j (by omega))
    (fun j hj ↦ hfinUV j (by omega)) i (by omega), ?_⟩
  have hmv := eulerChar4_mayerVietoris_of_inter_four hU hV hUV hfinU hfinV hfinUV hUV4
  rw [← eulerChar4_eq_of_homeomorph eS, ← eulerChar4_eq_of_homeomorph eU,
    ← eulerChar4_eq_of_homeomorph eV] at hmv
  exact hmv

/-! ### Section 3: Circle-factor vanishing `eulerChar4 (Circle × Y) = 0` via Mayer–Vietoris -/

section CircleFactor

/-- Upper open arc `S¹ \ {-i}` covering the circle. -/
abbrev upperArc : Set Circle := TauCeti.CircleArcs.upper

/-- Lower open arc `S¹ \ {i}` covering the circle. -/
abbrev lowerArc : Set Circle := TauCeti.CircleArcs.lower

/-- Points in `upperArc ∩ lowerArc` have imaginary part in `(-1, 1)`. -/
theorem im_mem_Ioo_of_mem_inter {z : Circle} (hz : z ∈ upperArc ∩ lowerArc) :
    (z : ℂ).im ∈ Ioo (-1 : ℝ) 1 := by
  have hre : (z : ℂ).re ≠ 0 := TauCeti.CircleArcs.re_ne_zero_of_mem_inter hz
  have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h1
    nlinarith
  have hre2 : 0 < (z : ℂ).re ^ 2 := sq_pos_of_ne_zero hre
  have him2 : (z : ℂ).im ^ 2 < 1 := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- For `y ∈ (-1, 1)`, `1 - y^2 > 0`. -/
theorem one_sub_sq_pos {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - y ^ 2 := by
  have h1 : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
  linarith

/-- Inverse map of `interArcsHomeomorph`, mapping `(b, y) ∈ Bool × (-1, 1)` to the corresponding
point on the right (`true`) or left (`false`) open semicircle. -/
def interArcsInv (p : Bool × Ioo (-1 : ℝ) 1) : ↥(upperArc ∩ lowerArc) :=
  let r : ℝ := Real.sqrt (1 - (p.2 : ℝ) ^ 2)
  let x : ℝ := if p.1 then r else -r
  let w : ℂ := ⟨x, p.2⟩
  have hrpos : 0 < r := Real.sqrt_pos.mpr (one_sub_sq_pos p.2.property)
  have hxne : x ≠ 0 := by
    cases h : p.1
    · simp only [x, h, Bool.false_eq_true, ↓reduceIte]
      exact neg_ne_zero.mpr hrpos.ne'
    · simp only [x, h, ↓reduceIte]
      exact hrpos.ne'
  have hw : w ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
    have hx2 : x ^ 2 = 1 - (p.2 : ℝ) ^ 2 := by
      cases h : p.1 <;> simp only [x, h, Bool.false_eq_true, ↓reduceIte, neg_sq] <;>
        exact Real.sq_sqrt (one_sub_sq_pos p.2.property).le
    change x * x + (p.2 : ℝ) * (p.2 : ℝ) = 1
    nlinarith
  ⟨⟨w, hw⟩, ⟨TauCeti.CircleArcs.mem_upper.mpr fun h ↦
      hxne (by simpa [w] using congrArg Complex.re h),
    TauCeti.CircleArcs.mem_lower.mpr fun h ↦
      hxne (by simpa [w] using congrArg Complex.re h)⟩⟩

/-- The overlap of the two open arcs covering `Circle` is homeomorphic to `Bool × Ioo (-1) 1`
(two disjoint open intervals). -/
def interArcsHomeomorph : ↥(upperArc ∩ lowerArc) ≃ₜ Bool × Ioo (-1 : ℝ) 1 where
  toFun z := (decide (0 < (z.val : ℂ).re), ⟨(z.val : ℂ).im, im_mem_Ioo_of_mem_inter z.property⟩)
  invFun := interArcsInv
  left_inv z := by
    apply Subtype.ext
    apply Circle.ext
    have hre : (z.val : ℂ).re ≠ 0 := TauCeti.CircleArcs.re_ne_zero_of_mem_inter z.property
    have hnorm : (z.val : ℂ).re ^ 2 + (z.val : ℂ).im ^ 2 = 1 := by
      have h1 := Complex.normSq_eq_norm_sq (z.val : ℂ)
      rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h1
      nlinarith
    have hsq : 1 - (z.val : ℂ).im ^ 2 = (z.val : ℂ).re ^ 2 := by linarith
    apply Complex.ext
    · simp only [interArcsInv, hsq, decide_eq_true_eq]
      rcases lt_or_gt_of_ne hre with hlt | hgt
      · simp [not_lt.mpr hlt.le, Real.sqrt_sq_eq_abs, abs_of_neg hlt]
      · simp [hgt, Real.sqrt_sq hgt.le]
    · rfl
  right_inv p := by
    have hrpos : 0 < Real.sqrt (1 - (p.2 : ℝ) ^ 2) :=
      Real.sqrt_pos.mpr (one_sub_sq_pos p.2.property)
    rcases p with ⟨b, y⟩
    cases b
    · apply Prod.ext
      · simp [interArcsInv, not_lt.mpr (neg_nonpos.mpr hrpos.le)]
      · rfl
    · apply Prod.ext
      · simp [interArcsInv, hrpos]
      · rfl
  continuous_toFun := by
    have hre : Continuous (fun z : ↥(upperArc ∩ lowerArc) ↦ (z.val : ℂ).re) :=
      Complex.continuous_re.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    have him : Continuous (fun z : ↥(upperArc ∩ lowerArc) ↦ (z.val : ℂ).im) :=
      Complex.continuous_im.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    refine Continuous.prodMk ?_ (him.subtype_mk _)
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have hset : (fun z : ↥(upperArc ∩ lowerArc) ↦ decide (0 < (z.val : ℂ).re)) ⁻¹' {false} =
          {z | (z.val : ℂ).re < 0} := by
        ext z
        have hne := TauCeti.CircleArcs.re_ne_zero_of_mem_inter z.property
        simp only [mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt, mem_ofPred_eq]
        exact ⟨fun h ↦ lt_of_le_of_ne h hne, fun h ↦ h.le⟩
      rw [hset]
      exact isOpen_lt hre continuous_const
    · have hset : (fun z : ↥(upperArc ∩ lowerArc) ↦ decide (0 < (z.val : ℂ).re)) ⁻¹' {true} =
          {z | 0 < (z.val : ℂ).re} := by
        ext z
        simp
      rw [hset]
      exact isOpen_lt continuous_const hre
  continuous_invFun := by
    have hy : Continuous (fun p : Bool × Ioo (-1 : ℝ) 1 ↦ (p.2 : ℝ)) :=
      continuous_subtypeVal.comp continuous_snd
    have hr : Continuous (fun p : Bool × Ioo (-1 : ℝ) 1 ↦ Real.sqrt (1 - (p.2 : ℝ) ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (hy.pow 2))
    have hx : Continuous (fun p : Bool × Ioo (-1 : ℝ) 1 ↦
        if p.1 then Real.sqrt (1 - (p.2 : ℝ) ^ 2) else -Real.sqrt (1 - (p.2 : ℝ) ^ 2)) := by
      rw [continuous_iff_continuousAt]
      rintro ⟨b, y⟩
      have hnhds : ({b} ×ˢ (Set.univ : Set (Ioo (-1 : ℝ) 1))) ∈ nhds (b, y) :=
        ((isOpen_discrete _).prod isOpen_univ).mem_nhds ⟨rfl, trivial⟩
      have hcont : ContinuousOn (fun p : Bool × Ioo (-1 : ℝ) 1 ↦
          if p.1 then Real.sqrt (1 - (p.2 : ℝ) ^ 2) else -Real.sqrt (1 - (p.2 : ℝ) ^ 2))
          ({b} ×ˢ Set.univ) := by
        cases b
        · exact hr.neg.continuousOn.congr fun p hp ↦ by
            have hb : p.1 = false := hp.1
            simp [hb]
        · exact hr.continuousOn.congr fun p hp ↦ by
            have hb : p.1 = true := hp.1
            simp [hb]
      exact hcont.continuousAt hnhds
    have hcomplex : Continuous (fun p : Bool × Ioo (-1 : ℝ) 1 ↦ (interArcsInv p).val.val) :=
      ((Complex.continuous_ofReal.comp hx).add
        ((Complex.continuous_ofReal.comp hy).mul (continuous_const (y := Complex.I)))).congr
        fun p ↦ by
          apply Complex.ext <;> simp [interArcsInv]
    exact (hcomplex.subtype_mk _).subtype_mk _

/-- The overlap of the two open arcs covering `Circle` is homotopy equivalent to `Bool × I`. -/
def interArcsHomotopyEquiv :
    ContinuousMap.HomotopyEquiv ↥(upperArc ∩ lowerArc) (Bool × I) := by
  letI : ContractibleSpace (Ioo (-1 : ℝ) 1) :=
    (convex_Ioo (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  letI : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  let eInt : ContinuousMap.HomotopyEquiv (Ioo (-1 : ℝ) 1) I :=
    (Classical.choice (ContractibleSpace.hequiv_unit _)).trans
      (Classical.choice (ContractibleSpace.hequiv_unit _)).symm
  exact interArcsHomeomorph.toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.refl Bool).prodCongr eInt)

private def circleCoverU (Y : Type) : Set (Circle × Y) := upperArc ×ˢ Set.univ
private def circleCoverV (Y : Type) : Set (Circle × Y) := lowerArc ×ˢ Set.univ

private theorem isOpen_circleCoverU (Y : Type) [TopologicalSpace Y] :
    IsOpen (circleCoverU Y) := TauCeti.CircleArcs.isOpen_upper.prod isOpen_univ

private theorem isOpen_circleCoverV (Y : Type) [TopologicalSpace Y] :
    IsOpen (circleCoverV Y) := TauCeti.CircleArcs.isOpen_lower.prod isOpen_univ

private theorem circleCover_union (Y : Type) :
    circleCoverU Y ∪ circleCoverV Y = Set.univ := by
  ext ⟨z, y⟩
  have hz : z ∈ upperArc ∪ lowerArc := TauCeti.CircleArcs.upper_union_lower.symm ▸ mem_univ z
  simpa [circleCoverU, circleCoverV] using hz

private def circleCoverU_hequiv (Y : Type) [TopologicalSpace Y] :
    ContinuousMap.HomotopyEquiv ↥(circleCoverU Y) Y :=
  letI : ContractibleSpace upperArc := TauCeti.CircleArcs.contractibleSpace_upper
  (((Homeomorph.Set.prod upperArc (Set.univ : Set Y)).trans
    ((Homeomorph.refl upperArc).prodCongr (Homeomorph.Set.univ Y))).toHomotopyEquiv).trans
    (prodContractibleLeftEquiv upperArc Y)

private def circleCoverV_hequiv (Y : Type) [TopologicalSpace Y] :
    ContinuousMap.HomotopyEquiv ↥(circleCoverV Y) Y :=
  letI : ContractibleSpace lowerArc := TauCeti.CircleArcs.contractibleSpace_lower
  (((Homeomorph.Set.prod lowerArc (Set.univ : Set Y)).trans
    ((Homeomorph.refl lowerArc).prodCongr (Homeomorph.Set.univ Y))).toHomotopyEquiv).trans
    (prodContractibleLeftEquiv lowerArc Y)

private def circleCoverInter_hequiv (Y : Type) [TopologicalSpace Y] :
    ContinuousMap.HomotopyEquiv ↥(circleCoverU Y ∩ circleCoverV Y) (Bool × Y) := by
  have hset : circleCoverU Y ∩ circleCoverV Y = (upperArc ∩ lowerArc) ×ˢ (Set.univ : Set Y) := by
    ext p; simp [circleCoverU, circleCoverV]
  let e1 : ↥(circleCoverU Y ∩ circleCoverV Y) ≃ₜ ↥(upperArc ∩ lowerArc) × Y :=
    (Homeomorph.setCongr hset).trans <|
      (Homeomorph.Set.prod (upperArc ∩ lowerArc) (Set.univ : Set Y)).trans
        ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ Y))
  letI : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  let e2 : ContinuousMap.HomotopyEquiv ((Bool × I) × Y) (Bool × Y) :=
    (Homeomorph.prodAssoc Bool I Y).toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.refl Bool).prodCongr (prodContractibleLeftEquiv I Y))
  exact e1.toHomotopyEquiv.trans <|
    ((interArcsHomotopyEquiv.prodCongr (ContinuousMap.HomotopyEquiv.refl Y)).trans e2)

/-- Finiteness of `ratHomology Y` through degree `N` transfers to `Circle × Y`. -/
theorem finite_ratHomology_circle_prod {Y : Type} [TopologicalSpace Y] {N : ℕ}
    (hfin : ∀ i ≤ N, Module.Finite ℚ (ratHomology Y i)) :
    ∀ i ≤ N, Module.Finite ℚ (ratHomology (Circle × Y) i) := by
  refine mayerVietoris_finite_of_pieces (isOpen_circleCoverU Y) (isOpen_circleCoverV Y)
    (circleCover_union Y)
    (fun i hi ↦ finite_ratHomology_of_homotopyEquiv (circleCoverU_hequiv Y).symm (hfin i hi))
    (fun i hi ↦ finite_ratHomology_of_homotopyEquiv (circleCoverV_hequiv Y).symm (hfin i hi))
    (fun i hi ↦ finite_ratHomology_of_homotopyEquiv (circleCoverInter_hequiv Y).symm ?_)
  exact finite_ratHomology_of_homeomorph (boolProdHomeomorphSum Y).symm
    (finite_ratHomology_sum (hfin i hi) (hfin i hi))

/-- Vanishing transfer for `Circle × Y`: if `H_{n+1}(Y; ℚ) = 0` and `H_n(Y; ℚ) = 0`, then
`H_{n+1}(Circle × Y; ℚ) = 0`. -/
theorem isZero_ratHomology_circle_prod_succ {Y : Type} [TopologicalSpace Y] (n : ℕ)
    (h1 : Limits.IsZero (ratHomology Y (n + 1)))
    (h0 : Limits.IsZero (ratHomology Y n)) :
    Limits.IsZero (ratHomology (Circle × Y) (n + 1)) := by
  refine mayerVietoris_isZero_of_pieces (isOpen_circleCoverU Y) (isOpen_circleCoverV Y)
    (circleCover_union Y) n
    (isZero_ratHomology_of_homotopyEquiv (circleCoverU_hequiv Y).symm h1)
    (isZero_ratHomology_of_homotopyEquiv (circleCoverV_hequiv Y).symm h1)
    (isZero_ratHomology_of_homotopyEquiv (circleCoverInter_hequiv Y).symm ?_)
  exact isZero_ratHomology_of_homeomorph (boolProdHomeomorphSum Y).symm
    (isZero_ratHomology_sum h0 h0)

/-- **Circle-factor vanishing via Mayer–Vietoris** (when `H₄(Y; ℚ) = 0`):
for any space `Y` with finite-dimensional `ratHomology` in degrees `< 5` and `H₄(Y; ℚ) = 0`,
`eulerChar4 (Circle × Y) = 0`. Covers every 3-manifold bar factor, every surface, every disk,
and every solid torus. -/
theorem eulerChar4_circle_prod {Y : Type} [TopologicalSpace Y]
    (hfin : ∀ i < 5, Module.Finite ℚ (ratHomology Y i))
    (h4 : Limits.IsZero (ratHomology Y 4)) :
    eulerChar4 (Circle × Y) = 0 := by
  have hfinU : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(circleCoverU Y) i) :=
    fun i hi ↦ finite_ratHomology_of_homotopyEquiv (circleCoverU_hequiv Y).symm (hfin i hi)
  have hfinV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(circleCoverV Y) i) :=
    fun i hi ↦ finite_ratHomology_of_homotopyEquiv (circleCoverV_hequiv Y).symm (hfin i hi)
  have hfinUV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(circleCoverU Y ∩ circleCoverV Y) i) :=
    fun i hi ↦ finite_ratHomology_of_homotopyEquiv (circleCoverInter_hequiv Y).symm
      (finite_ratHomology_of_homeomorph (boolProdHomeomorphSum Y).symm
        (finite_ratHomology_sum (hfin i hi) (hfin i hi)))
  have hUV4 : Limits.IsZero (ratHomology ↥(circleCoverU Y ∩ circleCoverV Y) 4) :=
    isZero_ratHomology_of_homotopyEquiv (circleCoverInter_hequiv Y).symm
      (isZero_ratHomology_of_homeomorph (boolProdHomeomorphSum Y).symm
        (isZero_ratHomology_sum h4 h4))
  have hmv := eulerChar4_mayerVietoris_of_inter_four (isOpen_circleCoverU Y)
    (isOpen_circleCoverV Y) (circleCover_union Y) hfinU hfinV hfinUV hUV4
  rw [eulerChar4_eq_of_homotopyEquiv (circleCoverU_hequiv Y),
    eulerChar4_eq_of_homotopyEquiv (circleCoverV_hequiv Y),
    eulerChar4_eq_of_homotopyEquiv (circleCoverInter_hequiv Y),
    eulerChar4_boolProd hfin] at hmv
  linarith

/-- **Circle-factor vanishing via Mayer–Vietoris** (when `H₅(Circle × Y; ℚ) = 0`). -/
theorem eulerChar4_circle_prod_of_isZero_five {Y : Type} [TopologicalSpace Y]
    (hfin : ∀ i < 5, Module.Finite ℚ (ratHomology Y i))
    (h5 : Limits.IsZero (ratHomology (Circle × Y) 5)) :
    eulerChar4 (Circle × Y) = 0 := by
  have hfinU : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(circleCoverU Y) i) :=
    fun i hi ↦ finite_ratHomology_of_homotopyEquiv (circleCoverU_hequiv Y).symm (hfin i hi)
  have hfinV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(circleCoverV Y) i) :=
    fun i hi ↦ finite_ratHomology_of_homotopyEquiv (circleCoverV_hequiv Y).symm (hfin i hi)
  have hfinUV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(circleCoverU Y ∩ circleCoverV Y) i) :=
    fun i hi ↦ finite_ratHomology_of_homotopyEquiv (circleCoverInter_hequiv Y).symm
      (finite_ratHomology_of_homeomorph (boolProdHomeomorphSum Y).symm
        (finite_ratHomology_sum (hfin i hi) (hfin i hi)))
  have hmv := eulerChar4_mayerVietoris (isOpen_circleCoverU Y)
    (isOpen_circleCoverV Y) (circleCover_union Y) hfinU hfinV hfinUV h5
  rw [eulerChar4_eq_of_homotopyEquiv (circleCoverU_hequiv Y),
    eulerChar4_eq_of_homotopyEquiv (circleCoverV_hequiv Y),
    eulerChar4_eq_of_homotopyEquiv (circleCoverInter_hequiv Y),
    eulerChar4_boolProd hfin] at hmv
  linarith

theorem eulerChar4_prod_circle {Y : Type} [TopologicalSpace Y]
    (hfin : ∀ i < 5, Module.Finite ℚ (ratHomology Y i))
    (h4 : Limits.IsZero (ratHomology Y 4)) :
    eulerChar4 (Y × Circle) = 0 :=
  (eulerChar4_eq_of_homeomorph (Homeomorph.prodComm Y Circle)).trans
    (eulerChar4_circle_prod hfin h4)

theorem eulerChar4_circle : eulerChar4 Circle = 0 := by
  rw [← eulerChar4_prod_contractible_right Circle Unit]
  exact eulerChar4_circle_prod (fun i _ ↦ finite_ratHomology_of_contractible Unit i)
    (ratHomology_contractible_succ_isZero Unit 3)

end CircleFactor

/-! ### Section 4: Geometric C6 block corollaries -/

/-- **Polygon cap / torus product vanishing**: `eulerChar4 (Circle × Circle × Y) = 0` whenever
`Y` has finite-dimensional `ratHomology` in degrees `< 5` and `H₃(Y) = H₄(Y) = 0`. -/
theorem eulerChar4_circle_circle_prod {Y : Type} [TopologicalSpace Y]
    (hfin : ∀ i < 5, Module.Finite ℚ (ratHomology Y i))
    (h3 : Limits.IsZero (ratHomology Y 3))
    (h4 : Limits.IsZero (ratHomology Y 4)) :
    eulerChar4 (Circle × Circle × Y) = 0 :=
  eulerChar4_circle_prod
    (fun i hi ↦ finite_ratHomology_circle_prod (N := 4)
      (fun j hj ↦ hfin j (by omega)) i (by omega))
    (isZero_ratHomology_circle_prod_succ 3 h4 h3)

/-- Any torus product with a contractible factor (such as `T² × D²`) has `eulerChar4 = 0`,
finite-dimensional rational homology, and vanishing homology in degrees `≥ 3`. -/
theorem eulerChar4_torus_prod_contractible (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y] :
    (∀ i, Module.Finite ℚ (ratHomology ((Circle × Circle) × Y) i)) ∧
      (∀ i ≥ 3, Limits.IsZero (ratHomology ((Circle × Circle) × Y) i)) ∧
      eulerChar4 ((Circle × Circle) × Y) = 0 := by
  have e : ((Circle × Circle) × Y) ≃ₜ Circle × (Circle × Y) :=
    Homeomorph.prodAssoc Circle Circle Y
  have hfin1 : ∀ i, Module.Finite ℚ (ratHomology (Circle × Y) i) := fun i ↦
    finite_ratHomology_circle_prod (fun j _ ↦ finite_ratHomology_of_contractible Y j) i le_rfl
  have hz1 : ∀ i ≥ 2, Limits.IsZero (ratHomology (Circle × Y) i) := fun i hi ↦ by
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
    exact isZero_ratHomology_circle_prod_succ (n + 1)
      (ratHomology_contractible_succ_isZero Y (n + 1))
      (ratHomology_contractible_succ_isZero Y n)
  have hfin2 : ∀ i, Module.Finite ℚ (ratHomology (Circle × (Circle × Y)) i) := fun i ↦
    finite_ratHomology_circle_prod (fun j _ ↦ hfin1 j) i le_rfl
  have hz2 : ∀ i ≥ 3, Limits.IsZero (ratHomology (Circle × (Circle × Y)) i) := fun i hi ↦ by
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 3 := ⟨i - 3, by omega⟩
    exact isZero_ratHomology_circle_prod_succ (n + 2)
      (hz1 (n + 3) (by omega)) (hz1 (n + 2) (by omega))
  refine ⟨fun i ↦ finite_ratHomology_of_homeomorph e.symm (hfin2 i),
    fun i hi ↦ isZero_ratHomology_of_homeomorph e.symm (hz2 i hi), ?_⟩
  rw [eulerChar4_eq_of_homeomorph e]
  exact eulerChar4_circle_circle_prod
    (fun i _ ↦ finite_ratHomology_of_contractible Y i)
    (ratHomology_contractible_succ_isZero Y 2)
    (ratHomology_contractible_succ_isZero Y 3)

/-- Every polygon cap `cap : TorusCap X` (`T² × E2`) has `eulerChar4 = 0`, finite `ratHomology`,
and vanishing homology in degrees `≥ 3`. -/
theorem eulerChar4_torusCap {X : ClosedSmooth4} (cap : TorusCap X) :
    (∀ i, Module.Finite ℚ (ratHomology ↥(Set.range cap.ι) i)) ∧
      (∀ i ≥ 3, Limits.IsZero (ratHomology ↥(Set.range cap.ι) i)) ∧
      eulerChar4 ↥(Set.range cap.ι) = 0 := by
  have e : ((Circle × Circle) × E2) ≃ₜ ↥(Set.range cap.ι) :=
    cap.isOpenEmbedding.isEmbedding.toHomeomorph
  obtain ⟨hfin, hz, hχ⟩ := eulerChar4_torus_prod_contractible E2
  exact ⟨fun i ↦ finite_ratHomology_of_homeomorph e (hfin i),
    fun i hi ↦ isZero_ratHomology_of_homeomorph e (hz i hi),
    (eulerChar4_eq_of_homeomorph e.symm).trans hχ⟩

/-- **Handle/cable bar vanishing**: every handle or cable bar `Circle × H` (bars `03, 12, 45, 67`)
whose 3-dimensional factor `H` has finite `ratHomology` in degrees `< 5` and `H₄(H; ℚ) = 0` has
`eulerChar4 (Circle × H) = 0`. -/
theorem eulerChar4_handleBar {H : Type} [TopologicalSpace H]
    (hfin : ∀ i < 5, Module.Finite ℚ (ratHomology H i))
    (h4 : Limits.IsZero (ratHomology H 4)) :
    eulerChar4 (Circle × H) = 0 :=
  eulerChar4_circle_prod hfin h4

/-- **Placed handle bar vanishing**: any `PlacedHandleBar` in a closed smooth four-manifold has
`eulerChar4 = 0`. -/
theorem eulerChar4_placedHandleBar {X : ClosedSmooth4} {cut : Cut X} {B : BarGroups} {i : Fin 3}
    (bar : PlacedHandleBar cut B i)
    (hfin : ∀ k < 5, Module.Finite ℚ (ratHomology bar.marked.space.carrier k))
    (h4 : Limits.IsZero (ratHomology bar.marked.space.carrier 4)) :
    eulerChar4 ↥(Set.range bar.place) = 0 := by
  have e : (Circle × bar.marked.space.carrier) ≃ₜ ↥(Set.range bar.place) :=
    bar.place_embedding.isEmbedding.toHomeomorph
  exact (eulerChar4_eq_of_homeomorph e.symm).trans (eulerChar4_handleBar hfin h4)

/-- **Seam/pants overlap vanishing**: every `Circle × S` seam or pants collar overlap (with
`H₄(S; ℚ) = 0`) has `eulerChar4 (Circle × S) = 0`. -/
theorem eulerChar4_seamOverlap {S : Type} [TopologicalSpace S]
    (hfin : ∀ i < 5, Module.Finite ℚ (ratHomology S i))
    (h4 : Limits.IsZero (ratHomology S 4)) :
    eulerChar4 (Circle × S) = 0 :=
  eulerChar4_circle_prod hfin h4

/-! #### Polar coordinates on annuli, punctured plane, pair of pants, 4-holed sphere, and `O` -/

/-- Polar homeomorphism `{z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ≃ₜ Circle × Ioo a b` for `0 ≤ a`. -/
def annulusHomeomorph {a b : ℝ} (ha : 0 ≤ a) :
    ↥({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) ≃ₜ Circle × Ioo a b where
  toFun z :=
    (⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
        have hr : 0 < ‖(z : ℂ)‖ := ha.trans_lt z.property.1
        change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_self hr.ne']⟩,
      ⟨‖(z : ℂ)‖, z.property⟩)
  invFun q :=
    ⟨((q.2 : ℝ) : ℂ) * (q.1 : ℂ), by
      have hr : 0 < (q.2 : ℝ) := ha.trans_lt q.2.property.1
      change a < ‖((q.2 : ℝ) : ℂ) * (q.1 : ℂ)‖ ∧ ‖((q.2 : ℝ) : ℂ) * (q.1 : ℂ)‖ < b
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact q.2.property⟩
  left_inv z := Subtype.ext (by
    have hr : 0 < ‖(z : ℂ)‖ := ha.trans_lt z.property.1
    have hrc : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    change (‖(z : ℂ)‖ : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = z
    exact mul_div_cancel₀ _ hrc)
  right_inv q := by
    have hr : 0 < (q.2 : ℝ) := ha.trans_lt q.2.property.1
    have hnorm : ‖((q.2 : ℝ) : ℂ) * (q.1 : ℂ)‖ = (q.2 : ℝ) := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    apply Prod.ext
    · apply Circle.ext
      change ((q.2 : ℝ) : ℂ) * (q.1 : ℂ) / (‖((q.2 : ℝ) : ℂ) * (q.1 : ℂ)‖ : ℂ) = (q.1 : ℂ)
      rw [hnorm, mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]
    · exact Subtype.ext hnorm
  continuous_toFun := by
    have hval : Continuous (fun z : ↥({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) ↦ (z : ℂ)) :=
      continuous_subtypeVal
    have hnorm : Continuous (fun z : ↥({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) ↦ ‖(z : ℂ)‖) :=
      continuous_norm.comp hval
    have hdir : Continuous (fun z : ↥({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) ↦
        (z : ℂ) / (‖(z : ℂ)‖ : ℂ)) :=
      hval.div (Complex.continuous_ofReal.comp hnorm) fun z ↦ by
        exact_mod_cast (ha.trans_lt z.property.1).ne'
    exact Continuous.prodMk (Continuous.subtype_mk hdir _) (Continuous.subtype_mk hnorm _)
  continuous_invFun := by
    have h1 : Continuous (fun q : Circle × Ioo a b ↦ ((q.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_snd)
    have h2 : Continuous (fun q : Circle × Ioo a b ↦ (q.1 : ℂ)) :=
      continuous_subtypeVal.comp continuous_fst
    exact (h1.mul h2).subtype_mk _

/-- Polar homeomorphism `{z : ℂ | a < ‖z‖} ≃ₜ Circle × Ioi a` for `0 ≤ a`. -/
def outerAnnulusHomeomorph {a : ℝ} (ha : 0 ≤ a) :
    ↥({z : ℂ | a < ‖z‖}) ≃ₜ Circle × Ioi a where
  toFun z :=
    (⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
        have hr : 0 < ‖(z : ℂ)‖ := ha.trans_lt z.property
        change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_self hr.ne']⟩,
      ⟨‖(z : ℂ)‖, z.property⟩)
  invFun q :=
    ⟨((q.2 : ℝ) : ℂ) * (q.1 : ℂ), by
      have hr : 0 < (q.2 : ℝ) := ha.trans_lt q.2.property
      change a < ‖((q.2 : ℝ) : ℂ) * (q.1 : ℂ)‖
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact q.2.property⟩
  left_inv z := Subtype.ext (by
    have hr : 0 < ‖(z : ℂ)‖ := ha.trans_lt z.property
    have hrc : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    change (‖(z : ℂ)‖ : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = z
    exact mul_div_cancel₀ _ hrc)
  right_inv q := by
    have hr : 0 < (q.2 : ℝ) := ha.trans_lt q.2.property
    have hnorm : ‖((q.2 : ℝ) : ℂ) * (q.1 : ℂ)‖ = (q.2 : ℝ) := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    apply Prod.ext
    · apply Circle.ext
      change ((q.2 : ℝ) : ℂ) * (q.1 : ℂ) / (‖((q.2 : ℝ) : ℂ) * (q.1 : ℂ)‖ : ℂ) = (q.1 : ℂ)
      rw [hnorm, mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]
    · exact Subtype.ext hnorm
  continuous_toFun := by
    have hval : Continuous (fun z : ↥({z : ℂ | a < ‖z‖}) ↦ (z : ℂ)) := continuous_subtypeVal
    have hnorm : Continuous (fun z : ↥({z : ℂ | a < ‖z‖}) ↦ ‖(z : ℂ)‖) :=
      continuous_norm.comp hval
    have hdir : Continuous (fun z : ↥({z : ℂ | a < ‖z‖}) ↦ (z : ℂ) / (‖(z : ℂ)‖ : ℂ)) :=
      hval.div (Complex.continuous_ofReal.comp hnorm) fun z ↦ by
        exact_mod_cast (ha.trans_lt z.property).ne'
    exact Continuous.prodMk (Continuous.subtype_mk hdir _) (Continuous.subtype_mk hnorm _)
  continuous_invFun := by
    have h1 : Continuous (fun q : Circle × Ioi a ↦ ((q.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_snd)
    have h2 : Continuous (fun q : Circle × Ioi a ↦ (q.1 : ℂ)) :=
      continuous_subtypeVal.comp continuous_fst
    exact (h1.mul h2).subtype_mk _

/-- Every open annulus `{z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}` (`0 ≤ a < b`) has `eulerChar4 = 0`, finite
`ratHomology`, and vanishing homology in degrees `≥ 2`. -/
theorem eulerChar4_annulus {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (∀ i, Module.Finite ℚ (ratHomology ↥({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) i)) ∧
      (∀ i ≥ 2, Limits.IsZero (ratHomology ↥({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) i)) ∧
      eulerChar4 ↥({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) = 0 := by
  let _ : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.mpr hab)
  let e := annulusHomeomorph (b := b) ha
  refine ⟨fun i ↦ finite_ratHomology_of_homeomorph e.symm
      (finite_ratHomology_circle_prod (fun j _ ↦ finite_ratHomology_of_contractible _ j) i le_rfl),
    fun i hi ↦ ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
    exact isZero_ratHomology_of_homeomorph e.symm
      (isZero_ratHomology_circle_prod_succ (n + 1)
        (ratHomology_contractible_succ_isZero _ (n + 1))
        (ratHomology_contractible_succ_isZero _ n))
  · rw [eulerChar4_eq_of_homeomorph e]
    exact eulerChar4_circle_prod
      (fun i _ ↦ finite_ratHomology_of_contractible _ i)
      (ratHomology_contractible_succ_isZero _ 3)

/-- Every outer annulus `{z : ℂ | a < ‖z‖}` (`0 ≤ a`) has `eulerChar4 = 0`, finite `ratHomology`,
and vanishing homology in degrees `≥ 2`. -/
theorem eulerChar4_outerAnnulus {a : ℝ} (ha : 0 ≤ a) :
    (∀ i, Module.Finite ℚ (ratHomology ↥({z : ℂ | a < ‖z‖}) i)) ∧
      (∀ i ≥ 2, Limits.IsZero (ratHomology ↥({z : ℂ | a < ‖z‖}) i)) ∧
      eulerChar4 ↥({z : ℂ | a < ‖z‖}) = 0 := by
  let _ : ContractibleSpace (Ioi a) :=
    (convex_Ioi a).contractibleSpace ⟨a + 1, show a < a + 1 by linarith⟩
  let e := outerAnnulusHomeomorph ha
  refine ⟨fun i ↦ finite_ratHomology_of_homeomorph e.symm
      (finite_ratHomology_circle_prod (fun j _ ↦ finite_ratHomology_of_contractible _ j) i le_rfl),
    fun i hi ↦ ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
    exact isZero_ratHomology_of_homeomorph e.symm
      (isZero_ratHomology_circle_prod_succ (n + 1)
        (ratHomology_contractible_succ_isZero _ (n + 1))
        (ratHomology_contractible_succ_isZero _ n))
  · rw [eulerChar4_eq_of_homeomorph e]
    exact eulerChar4_circle_prod
      (fun i _ ↦ finite_ratHomology_of_contractible _ i)
      (ratHomology_contractible_succ_isZero _ 3)

/-- The punctured plane `ℂ \ {z}` has `eulerChar4 = 0`, finite `ratHomology`, and vanishing
homology in degrees `≥ 2`. -/
theorem eulerChar4_puncturedPlane (z : ℂ) :
    (∀ i, Module.Finite ℚ (ratHomology ↥(({z} : Set ℂ)ᶜ) i)) ∧
      (∀ i ≥ 2, Limits.IsZero (ratHomology ↥(({z} : Set ℂ)ᶜ) i)) ∧
      eulerChar4 ↥(({z} : Set ℂ)ᶜ) = 0 := by
  let e : ↥(({z} : Set ℂ)ᶜ) ≃ₜ ↥({w : ℂ | (0 : ℝ) < ‖w‖}) :=
    (Homeomorph.addRight (-z)).subtype fun w ↦ by
      change w ≠ z ↔ 0 < ‖w + -z‖
      rw [← sub_eq_add_neg, norm_pos_iff, sub_ne_zero]
  obtain ⟨hfin, hz, hχ⟩ := eulerChar4_outerAnnulus le_rfl
  exact ⟨fun i ↦ finite_ratHomology_of_homeomorph e.symm (hfin i),
    fun i hi ↦ isZero_ratHomology_of_homeomorph e.symm (hz i hi),
    (eulerChar4_eq_of_homeomorph e).trans hχ⟩

/-- Removing disjoint closed sets `S, T` from `ℂ` subtracts `1` from the sum of Euler
characteristics, by Mayer–Vietoris on `ℂ = Sᶜ ∪ Tᶜ`. -/
private theorem eulerChar4_compl_union {S T : Set ℂ} (hS : IsClosed S) (hT : IsClosed T)
    (hd : Disjoint S T)
    (hfinS : ∀ i, Module.Finite ℚ (ratHomology ↥Sᶜ i))
    (hfinT : ∀ i, Module.Finite ℚ (ratHomology ↥Tᶜ i))
    (hzS : ∀ i ≥ 2, Limits.IsZero (ratHomology ↥Sᶜ i))
    (hzT : ∀ i ≥ 2, Limits.IsZero (ratHomology ↥Tᶜ i)) :
    (∀ i, Module.Finite ℚ (ratHomology ↥(S ∪ T)ᶜ i)) ∧
      (∀ i ≥ 2, Limits.IsZero (ratHomology ↥(S ∪ T)ᶜ i)) ∧
      eulerChar4 ↥(S ∪ T)ᶜ = eulerChar4 ↥Sᶜ + eulerChar4 ↥Tᶜ - 1 := by
  have hU : IsOpen Sᶜ := hS.isOpen_compl
  have hV : IsOpen Tᶜ := hT.isOpen_compl
  have hUV : Sᶜ ∪ Tᶜ = Set.univ := by
    rw [← compl_inter, disjoint_iff_inter_eq_empty.mp hd, compl_empty]
  have hfinI : ∀ i, Module.Finite ℚ (ratHomology ↥(Sᶜ ∩ Tᶜ) i) := fun i ↦
    mayerVietoris_finite_inter hU hV hUV (fun j _ ↦ hfinS j) (fun j _ ↦ hfinT j)
      (fun j _ ↦ finite_ratHomology_of_contractible ℂ j) i le_rfl
  have hzI : ∀ i ≥ 2, Limits.IsZero (ratHomology ↥(Sᶜ ∩ Tᶜ) i) := fun i hi ↦
    mayerVietoris_isZero_inter hU hV hUV i
      (ratHomology_contractible_succ_isZero ℂ i) (hzS i hi) (hzT i hi)
  have hmv := eulerChar4_mayerVietoris hU hV hUV
    (fun i _ ↦ hfinS i) (fun i _ ↦ hfinT i) (fun i _ ↦ hfinI i)
    (ratHomology_contractible_succ_isZero ℂ 4)
  rw [eulerChar4_contractible ℂ] at hmv
  rw [compl_union]
  exact ⟨hfinI, hzI, by linarith⟩

/-- **Pair of pants**: `ℂ \ {z₁, z₂}` (`z₁ ≠ z₂`) has `eulerChar4 = -1`, finite `ratHomology`,
and vanishing homology in degrees `≥ 2`. -/
theorem eulerChar4_pairOfPants {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) :
    (∀ i, Module.Finite ℚ (ratHomology ↥(({z₁, z₂} : Set ℂ)ᶜ) i)) ∧
      (∀ i ≥ 2, Limits.IsZero (ratHomology ↥(({z₁, z₂} : Set ℂ)ᶜ) i)) ∧
      eulerChar4 ↥(({z₁, z₂} : Set ℂ)ᶜ) = -1 := by
  have hset : ({z₁} : Set ℂ) ∪ {z₂} = {z₁, z₂} := by ext z; simp [or_comm]
  have hd : Disjoint ({z₁} : Set ℂ) {z₂} := by simp [hne]
  obtain ⟨hfin1, hz1, hχ1⟩ := eulerChar4_puncturedPlane z₁
  obtain ⟨hfin2, hz2, hχ2⟩ := eulerChar4_puncturedPlane z₂
  obtain ⟨hfin, hz, hχ⟩ := eulerChar4_compl_union isClosed_singleton isClosed_singleton hd
    hfin1 hfin2 hz1 hz2
  rw [hset] at hfin hz hχ
  refine ⟨hfin, hz, ?_⟩
  linarith

/-- **Four-holed sphere fiber** `F = ℂ \ {-1, 1, 3}` (Paper X, Section 2.1):
`eulerChar4 F = -2`, with finite `ratHomology` and vanishing homology in degrees `≥ 2`. -/
theorem eulerChar4_fourHoledSphere :
    (∀ i, Module.Finite ℚ (ratHomology ↥(KnotBar.puncturesᶜ : Set ℂ) i)) ∧
      (∀ i ≥ 2, Limits.IsZero (ratHomology ↥(KnotBar.puncturesᶜ : Set ℂ) i)) ∧
      eulerChar4 ↥(KnotBar.puncturesᶜ : Set ℂ) = -2 := by
  have hne : (1 : ℂ) ≠ 3 := by norm_num
  obtain ⟨hfin23, hz23, hχ23⟩ := eulerChar4_pairOfPants hne
  obtain ⟨hfin1, hz1, hχ1⟩ := eulerChar4_puncturedPlane (-1 : ℂ)
  have hd : Disjoint ({-1} : Set ℂ) {1, 3} := by
    rw [Set.disjoint_left]
    rintro z (rfl : z = -1) (h | h) <;> norm_num at h
  have hcl : IsClosed ({1, 3} : Set ℂ) :=
    ((Set.finite_singleton _).insert _).isClosed
  obtain ⟨hfin, hz, hχ⟩ := eulerChar4_compl_union isClosed_singleton hcl hd
    hfin1 hfin23 hz1 hz23
  have hset : ({-1} : Set ℂ) ∪ {1, 3} = KnotBar.punctures := by
    ext z; simp only [KnotBar.punctures, mem_union, mem_singleton_iff, mem_insert_iff]
  rw [hset] at hfin hz hχ
  refine ⟨hfin, hz, ?_⟩
  linarith

/-- **Abstract locally trivial bundle over a pair of pants**: any space `E` covered by two open
sets `U, V` with `U ≃ₕ F`, `V ≃ₕ F ⊕ F`, and `U ∩ V ≃ₕ (F ⊕ F) ⊕ (F ⊕ F)` (the slit-chart
decomposition of a pair of pants) satisfies `eulerChar4 E = -eulerChar4 F` whenever `F` has
finite `ratHomology` in degrees `< 5` and `H₄(F; ℚ) = 0`. For a 4-holed sphere fiber
(`eulerChar4 F = -2`), this yields `eulerChar4 E = 2`. -/
theorem eulerChar4_pantsBundle_of_slitCover {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (eU : ContinuousMap.HomotopyEquiv ↥U F)
    (eV : ContinuousMap.HomotopyEquiv ↥V (F ⊕ F))
    (eI : ContinuousMap.HomotopyEquiv ↥(U ∩ V) ((F ⊕ F) ⊕ (F ⊕ F)))
    (hfinF : ∀ i < 5, Module.Finite ℚ (ratHomology F i))
    (hF4 : Limits.IsZero (ratHomology F 4)) :
    (∀ i < 5, Module.Finite ℚ (ratHomology E i)) ∧
      eulerChar4 E = -eulerChar4 F := by
  have hfinFF : ∀ i < 5, Module.Finite ℚ (ratHomology (F ⊕ F) i) :=
    fun i hi ↦ finite_ratHomology_sum (hfinF i hi) (hfinF i hi)
  have hfinU : ∀ i < 5, Module.Finite ℚ (ratHomology ↥U i) :=
    fun i hi ↦ finite_ratHomology_of_homotopyEquiv eU.symm (hfinF i hi)
  have hfinV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥V i) :=
    fun i hi ↦ finite_ratHomology_of_homotopyEquiv eV.symm (hfinFF i hi)
  have hfinUV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(U ∩ V) i) :=
    fun i hi ↦ finite_ratHomology_of_homotopyEquiv eI.symm
      (finite_ratHomology_sum (hfinFF i hi) (hfinFF i hi))
  have hUV4 : Limits.IsZero (ratHomology ↥(U ∩ V) 4) :=
    isZero_ratHomology_of_homotopyEquiv eI.symm
      (isZero_ratHomology_sum (isZero_ratHomology_sum hF4 hF4)
        (isZero_ratHomology_sum hF4 hF4))
  have hmv := eulerChar4_mayerVietoris_of_inter_four hU hV hUV hfinU hfinV hfinUV hUV4
  rw [eulerChar4_eq_of_homotopyEquiv eU, eulerChar4_eq_of_homotopyEquiv eV,
    eulerChar4_eq_of_homotopyEquiv eI, eulerChar4_sum hfinFF hfinFF,
    eulerChar4_sum hfinF hfinF] at hmv
  exact ⟨fun i hi ↦ mayerVietoris_finite_of_pieces (N := 4) hU hV hUV
    (fun j hj ↦ hfinU j (by omega)) (fun j hj ↦ hfinV j (by omega))
    (fun j hj ↦ hfinUV j (by omega)) i (by omega), by linarith⟩

/-! #### Direct `eulerChar4` calculation on `KnotBar.BundleSpace` and `KnotBar.OSpace` -/

section ConcreteOSpace

open KnotBar

private theorem starConvex_baseA_local : StarConvex ℝ ((1 / 2 : ℝ) : ℂ) baseA := by
  intro w hw a b ha hb hab
  simp only [baseA, mem_ofPred_eq] at hw ⊢
  rcases hw with him | ⟨h0, h1⟩
  · by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      right
      simp only [one_smul, zero_smul, add_zero, Complex.ofReal_re]
      norm_num
    · left
      have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add]
      exact mul_ne_zero hbp.ne' him
  · right
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    constructor <;> nlinarith

private abbrev leftB : Set ℂ := {w | w.re < 1 / 2 ∧ (w.im ≠ 0 ∨ w.re < 0)}
private abbrev rightB : Set ℂ := {w | 1 / 2 < w.re ∧ (w.im ≠ 0 ∨ 1 < w.re)}

private theorem starConvex_leftB : StarConvex ℝ ((-1 : ℝ) : ℂ) leftB := by
  intro w ⟨hre, hcond⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  · rcases hcond with him | hneg
    · by_cases hb0 : b = 0
      · subst hb0
        have ha1 : a = 1 := by linarith
        subst ha1
        right
        simp only [one_smul, zero_smul, add_zero, Complex.ofReal_re]
        norm_num
      · left
        have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add]
        exact mul_ne_zero hbp.ne' him
    · right
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith

private theorem starConvex_rightB : StarConvex ℝ ((2 : ℝ) : ℂ) rightB := by
  intro w ⟨hre, hcond⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  · rcases hcond with him | hgt
    · by_cases hb0 : b = 0
      · subst hb0
        have ha1 : a = 1 := by linarith
        subst ha1
        right
        simp only [one_smul, zero_smul, add_zero, Complex.ofReal_re]
        norm_num
      · left
        have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add]
        exact mul_ne_zero hbp.ne' him
    · right
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith

private theorem baseB_eq_leftB_union_rightB : baseB = leftB ∪ rightB := by
  ext w
  simp only [baseB, leftB, rightB, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨hne, him | hlt | hgt⟩
    · rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h, Or.inl him⟩
      · exact Or.inr ⟨h, Or.inl him⟩
    · exact Or.inl ⟨by linarith, Or.inr hlt⟩
    · exact Or.inr ⟨by linarith, Or.inr hgt⟩
  · rintro (⟨hre, him | hlt⟩ | ⟨hre, him | hgt⟩)
    · exact ⟨hre.ne, Or.inl him⟩
    · exact ⟨hre.ne, Or.inr (Or.inl hlt)⟩
    · exact ⟨hre.ne', Or.inl him⟩
    · exact ⟨hre.ne', Or.inr (Or.inr hgt)⟩

open Classical in
private def prodOpenUnionHomeomorph {F Z : Type} [TopologicalSpace F] [TopologicalSpace Z]
    {S T : Set Z} (hS : IsOpen S) (hT : IsOpen T) (hd : Disjoint S T) :
    (F × ↥(S ∪ T)) ≃ₜ (F × ↥S) ⊕ (F × ↥T) where
  toFun p :=
    if h : (p.2 : Z) ∈ S then Sum.inl (p.1, ⟨p.2, h⟩)
    else Sum.inr (p.1, ⟨p.2, p.2.property.resolve_left h⟩)
  invFun s := s.elim (fun p ↦ (p.1, ⟨p.2, Or.inl p.2.property⟩))
    (fun p ↦ (p.1, ⟨p.2, Or.inr p.2.property⟩))
  left_inv p := by
    by_cases h : (p.2 : Z) ∈ S <;> simp [h]
  right_inv s := by
    rcases s with ⟨x, ⟨z, hz⟩⟩ | ⟨x, ⟨z, hz⟩⟩
    · simp [hz]
    · have hns : z ∉ S := Set.disjoint_right.mp hd hz
      simp [hns]
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x, ⟨z, hz⟩⟩
    rcases hz with hzS | hzT
    · have hopen : IsOpen ((Set.univ : Set F) ×ˢ (Subtype.val ⁻¹' S : Set ↥(S ∪ T))) :=
        isOpen_univ.prod (hS.preimage continuous_subtypeVal)
      have hnhds : ((Set.univ : Set F) ×ˢ (Subtype.val ⁻¹' S : Set ↥(S ∪ T))) ∈
          nhds (x, ⟨z, Or.inl hzS⟩) := hopen.mem_nhds ⟨trivial, hzS⟩
      let gS : F × ↥(S ∪ T) → ↥S := fun p ↦
        if h : (p.2 : Z) ∈ S then ⟨p.2, h⟩ else ⟨z, hzS⟩
      have hsub : ContinuousOn gS ((Set.univ : Set F) ×ˢ (Subtype.val ⁻¹' S : Set ↥(S ∪ T))) := by
        rw [IsInducing.subtypeVal.continuousOn_iff]
        exact (continuous_subtypeVal.comp continuous_snd).continuousOn.congr fun p hp ↦ by
          have hpS : (p.2 : Z) ∈ S := hp.2
          simp [gS, hpS]
      have hbase : ContinuousOn (fun p : F × ↥(S ∪ T) ↦ Sum.inl (β := F × ↥T) (p.1, gS p))
          ((Set.univ : Set F) ×ˢ (Subtype.val ⁻¹' S : Set ↥(S ∪ T))) :=
        continuous_inl.comp_continuousOn (continuousOn_fst.prodMk hsub)
      exact (hbase.congr fun p hp ↦ by
        have hpS : (p.2 : Z) ∈ S := hp.2
        simp [gS, hpS]).continuousAt hnhds
    · have hopen : IsOpen ((Set.univ : Set F) ×ˢ (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) :=
        isOpen_univ.prod (hT.preimage continuous_subtypeVal)
      have hnhds : ((Set.univ : Set F) ×ˢ (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) ∈
          nhds (x, ⟨z, Or.inr hzT⟩) := hopen.mem_nhds ⟨trivial, hzT⟩
      let gT : F × ↥(S ∪ T) → ↥T := fun p ↦
        if h : (p.2 : Z) ∈ T then ⟨p.2, h⟩ else ⟨z, hzT⟩
      have hsub : ContinuousOn gT ((Set.univ : Set F) ×ˢ (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) := by
        rw [IsInducing.subtypeVal.continuousOn_iff]
        exact (continuous_subtypeVal.comp continuous_snd).continuousOn.congr fun p hp ↦ by
          have hpT : (p.2 : Z) ∈ T := hp.2
          simp [gT, hpT]
      have hbase : ContinuousOn (fun p : F × ↥(S ∪ T) ↦ Sum.inr (α := F × ↥S) (p.1, gT p))
          ((Set.univ : Set F) ×ˢ (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) :=
        continuous_inr.comp_continuousOn (continuousOn_fst.prodMk hsub)
      exact (hbase.congr fun p hp ↦ by
        have hpT : (p.2 : Z) ∈ T := hp.2
        have hpNS : (p.2 : Z) ∉ S := Set.disjoint_right.mp hd hpT
        simp [gT, hpT, hpNS]).continuousAt hnhds
  continuous_invFun := Continuous.sumElim
    (continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).subtype_mk _))
    (continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).subtype_mk _))

private def axisCutHomeomorph (F : Type) [TopologicalSpace F] (r : ℝ) :
    ContinuousMap.HomotopyEquiv (F × ↥(({r} : Set ℝ)ᶜ)) (F ⊕ F) := by
  letI : ContractibleSpace (Iio r) := (convex_Iio r).contractibleSpace ⟨r - 1, by simp⟩
  letI : ContractibleSpace (Ioi r) := (convex_Ioi r).contractibleSpace ⟨r + 1, by simp⟩
  have hcut : Iio r ∪ Ioi r = ({r} : Set ℝ)ᶜ := by
    ext x; exact ne_iff_lt_or_gt.symm
  have hd : Disjoint (Iio r) (Ioi r) :=
    Set.disjoint_left.mpr fun x h₁ h₂ ↦ lt_asymm h₁ h₂
  let e1 : F × ↥(({r} : Set ℝ)ᶜ) ≃ₜ (F × ↥(Iio r)) ⊕ (F × ↥(Ioi r)) :=
    ((Homeomorph.refl F).prodCongr (Homeomorph.setCongr hcut.symm)).trans
      (prodOpenUnionHomeomorph isOpen_Iio isOpen_Ioi hd)
  exact e1.toHomotopyEquiv.trans
    (sumCongrHomotopyEquiv
      (prodContractibleRightEquiv F (Iio r))
      (prodContractibleRightEquiv F (Ioi r)))

/-- **Concrete pants bundle**: the starting monodromic bundle `KnotBar.BundleSpace` (four-holed
sphere fiber over pair of pants) has `eulerChar4 BundleSpace = 2` and finite `ratHomology` in
degrees `< 5`. -/
theorem eulerChar4_bundleSpace :
    (∀ i < 5, Module.Finite ℚ (ratHomology BundleSpace i)) ∧
      eulerChar4 BundleSpace = 2 := by
  let F := ↥(puncturesᶜ : Set ℂ)
  obtain ⟨hfinF, hzF, hχF⟩ := eulerChar4_fourHoledSphere
  let U : Set BundleSpace := Set.range (OpenGlue.inl bundleGlue)
  let V : Set BundleSpace := Set.range (OpenGlue.inr bundleGlue)
  have hU : IsOpen U := OpenGlue.isOpenEmbedding_inl.isOpen_range
  have hV : IsOpen V := OpenGlue.isOpenEmbedding_inr.isOpen_range
  have hUV : U ∪ V = Set.univ := OpenGlue.range_inl_union_range_inr
  -- `U ≃ₜ blockA ≃ₜ F × baseA ≃ₕ F`
  let _ : ContractibleSpace baseA :=
    starConvex_baseA_local.contractibleSpace ⟨(1 / 2 : ℝ), by simp [baseA]; norm_num⟩
  let eU0 : ↥U ≃ₜ blockA :=
    (OpenGlue.isOpenEmbedding_inl (e := bundleGlue)).isEmbedding.toHomeomorph.symm
  let eU : ContinuousMap.HomotopyEquiv ↥U F :=
    eU0.toHomotopyEquiv.trans <|
      (Homeomorph.Set.prod puncturesᶜ baseA).toHomotopyEquiv.trans
        (prodContractibleRightEquiv F baseA)
  -- `V ≃ₜ blockB ≃ₜ F × (leftB ∪ rightB) ≃ₜ (F × leftB) ⊕ (F × rightB) ≃ₕ F ⊕ F`
  let _ : ContractibleSpace leftB :=
    starConvex_leftB.contractibleSpace ⟨(-1 : ℝ), by simp [leftB]; norm_num⟩
  let _ : ContractibleSpace rightB :=
    starConvex_rightB.contractibleSpace ⟨(2 : ℝ), by simp [rightB]; norm_num⟩
  have hL : IsOpen leftB :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_ne_fun Complex.continuous_im continuous_const).union
        (isOpen_lt Complex.continuous_re continuous_const))
  have hR : IsOpen rightB :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_ne_fun Complex.continuous_im continuous_const).union
        (isOpen_lt continuous_const Complex.continuous_re))
  have hdLR : Disjoint leftB rightB :=
    Set.disjoint_left.mpr fun _ hl hr ↦ lt_asymm hl.1 hr.1
  let eV0 : ↥V ≃ₜ blockB :=
    (OpenGlue.isOpenEmbedding_inr (e := bundleGlue)).isEmbedding.toHomeomorph.symm
  let eV : ContinuousMap.HomotopyEquiv ↥V (F ⊕ F) :=
    eV0.toHomotopyEquiv.trans <|
      ((Homeomorph.Set.prod puncturesᶜ baseB).trans
        (((Homeomorph.refl F).prodCongr (Homeomorph.setCongr baseB_eq_leftB_union_rightB)).trans
          (prodOpenUnionHomeomorph hL hR hdLR))).toHomotopyEquiv.trans
        (sumCongrHomotopyEquiv
          (prodContractibleRightEquiv F leftB)
          (prodContractibleRightEquiv F rightB))
  -- `U ∩ V ≃ₜ overlapSet ≃ₜ (F × axisCut (1/2)) × axisCut 0 ≃ₕ (F ⊕ F) ⊕ (F ⊕ F)`
  let eOverlapSub : ↥overlapSet ≃ₜ ↥bundleGlue.source :=
    (IsEmbedding.subtypeVal (p := fun x : ℂ × ℂ ↦ x ∈ blockA)).homeomorphOfSubsetRange
      (show overlapSet ⊆ Set.range (Subtype.val : blockA → ℂ × ℂ) from by
        rw [Subtype.range_coe]
        exact fun p hp ↦ ⟨hp.1, Or.inl hp.2.2⟩) |>.symm
  let eOverlapUV : ↥(U ∩ V) ≃ₜ ↥overlapSet :=
    ((Homeomorph.setCongr OpenGlue.range_inl_inter_range_inr).trans
      ((OpenGlue.isOpenEmbedding_inl (e := bundleGlue)).isEmbedding.homeomorphImage
        bundleGlue.source).symm).trans eOverlapSub.symm
  let eCoords : ↥overlapSet ≃ₜ (F × ↥(({(1 / 2 : ℝ)} : Set ℝ)ᶜ)) × ↥(({(0 : ℝ)} : Set ℝ)ᶜ) :=
    (Homeomorph.Set.prod puncturesᶜ {w : ℂ | w.re ≠ 1 / 2 ∧ w.im ≠ 0}).trans <|
      (((Homeomorph.refl F).prodCongr
        ((Complex.equivRealProdCLM.toHomeomorph.subtype
          (p := fun w ↦ w.re ≠ 1 / 2 ∧ w.im ≠ 0)
          (q := fun z ↦ z ∈ ({1 / 2} : Set ℝ)ᶜ ×ˢ ({0} : Set ℝ)ᶜ)
          (fun _ ↦ Iff.rfl)).trans (Homeomorph.Set.prod _ _))).trans
        (Homeomorph.prodAssoc _ _ _).symm)
  let eI : ContinuousMap.HomotopyEquiv ↥(U ∩ V) ((F ⊕ F) ⊕ (F ⊕ F)) :=
    (eOverlapUV.trans eCoords).toHomotopyEquiv.trans <|
      (axisCutHomeomorph (F × ↥(({(1 / 2 : ℝ)} : Set ℝ)ᶜ)) 0).trans
        (sumCongrHomotopyEquiv
          (axisCutHomeomorph F (1 / 2))
          (axisCutHomeomorph F (1 / 2)))
  obtain ⟨hfin, hχ⟩ := eulerChar4_pantsBundle_of_slitCover hU hV hUV eU eV eI
    (fun i _ ↦ hfinF i) (hzF 4 (by omega))
  exact ⟨hfin, by rw [hχ, hχF]; norm_num⟩

private theorem fillGlue_target_eq_local :
    fillGlue.target = {q : fillBlock | (q : ℂ × ℂ).1 ≠ 0} := by
  rw [fillGlue, OpenGlue.partialHomeomorph_target]
  ext q
  simp only [mem_union, fillA, fillB, Opens.restr, fillAmbient, mem_ofPred_eq, mem_inter_iff,
    mem_preimage]
  constructor
  · rintro (⟨-, h0, -⟩ | ⟨-, h0, -⟩) <;> exact h0
  · intro h0
    have h1 : (1 : ℂ) + (q : ℂ × ℂ).1 ≠ 1 := by simp [h0]
    have h0' : (1 : ℂ) + (q : ℂ × ℂ).1 ≠ 0 := by
      intro he
      have hq1 : (q : ℂ × ℂ).1 = -1 := by linear_combination he
      have hlt : ‖(q : ℂ × ℂ).1‖ < 1 / 4 := q.property.1
      rw [hq1, norm_neg, norm_one] at hlt
      norm_num at hlt
    have hmem : (1 : ℂ) + (q : ℂ × ℂ).1 ∈ baseA ∪ baseB := by
      rw [baseA_union_baseB]
      exact ⟨h0', h1⟩
    rcases hmem with hA | hB
    · exact Or.inl ⟨q.property, h0, hA⟩
    · exact Or.inr ⟨q.property, h0, hB⟩

/-- **Corner-filled four-manifold `KnotBar.OSpace`**: filling the corner attaches
`D² × (S¹ × I)` along `(S¹ × I) × (S¹ × I)`, both of which have `Circle` factors (`χ = 0` and
`H₄ = 0`), so `eulerChar4 OSpace = 2`. -/
theorem eulerChar4_oSpace :
    (∀ i < 5, Module.Finite ℚ (ratHomology OSpace i)) ∧
      eulerChar4 OSpace = 2 := by
  obtain ⟨hfinB, hχB⟩ := eulerChar4_bundleSpace
  -- `fillBlock ≃ₜ B(0, 1/4) × annulus (1/2) 2`
  let _ : ContractibleSpace (Metric.ball (0 : ℂ) (1 / 4)) :=
    (convex_ball (0 : ℂ) (1 / 4)).contractibleSpace ⟨0, by norm_num⟩
  have hfillSet : fillSet = Metric.ball (0 : ℂ) (1 / 4) ×ˢ {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
    ext q; simp [fillSet, Metric.mem_ball, dist_zero_right]
  let eFill : fillBlock ≃ₜ Metric.ball (0 : ℂ) (1 / 4) × ↥({z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}) :=
    (Homeomorph.setCongr hfillSet).trans (Homeomorph.Set.prod _ _)
  obtain ⟨hfinAnn, hzAnn, hχAnn⟩ :=
    eulerChar4_annulus (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
  have hfinFill : ∀ i < 5, Module.Finite ℚ (ratHomology fillBlock i) := fun i _ ↦
    finite_ratHomology_of_homotopyEquiv
      (eFill.toHomotopyEquiv.trans (prodContractibleLeftEquiv _ _)).symm (hfinAnn i)
  have hχFill : eulerChar4 fillBlock = 0 := by
    rw [eulerChar4_eq_of_homeomorph eFill, eulerChar4_prod_contractible_left, hχAnn]
  -- `fillGlue.source ≃ₜ fillGlue.target ≃ₜ annulus 0 (1/4) × annulus (1/2) 2 ≃ₜ T² × Ioo × Ioo`
  have htargetSet : fillGlue.target =
      Subtype.val ⁻¹' ({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1 / 4} ×ˢ {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}) := by
    rw [fillGlue_target_eq_local]
    ext q
    change (q : ℂ × ℂ).1 ≠ 0 ↔
      (0 < ‖(q : ℂ × ℂ).1‖ ∧ ‖(q : ℂ × ℂ).1‖ < 1 / 4) ∧
        (1 / 2 < ‖(q : ℂ × ℂ).2‖ ∧ ‖(q : ℂ × ℂ).2‖ < 2)
    exact ⟨fun h ↦ ⟨⟨norm_pos_iff.mpr h, q.property.1⟩, q.property.2⟩,
      fun h ↦ norm_pos_iff.mp h.1.1⟩
  have hsub : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1 / 4} ×ˢ {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} ⊆
      Set.range (Subtype.val : fillBlock → ℂ × ℂ) := by
    rw [Subtype.range_coe]
    exact fun _ h ↦ ⟨h.1.2, h.2⟩
  let eTarget : ↥fillGlue.target ≃ₜ
      ↥({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1 / 4}) × ↥({z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}) :=
    (Homeomorph.setCongr htargetSet).trans <|
      ((IsEmbedding.subtypeVal.homeomorphOfSubsetRange hsub).trans (Homeomorph.Set.prod _ _))
  let ePolar : ↥({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1 / 4}) × ↥({z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}) ≃ₜ
      (Circle × Circle) × (Ioo (0 : ℝ) (1 / 4) × Ioo (1 / 2 : ℝ) 2) :=
    ((annulusHomeomorph (a := 0) (b := 1 / 4) le_rfl).prodCongr
      (annulusHomeomorph (a := 1 / 2) (b := 2) (by norm_num))).trans
      (Homeomorph.prodProdProdComm Circle (Ioo (0 : ℝ) (1 / 4)) Circle (Ioo (1 / 2 : ℝ) 2))
  let eSrc : ↥fillGlue.source ≃ₜ
      (Circle × Circle) × (Ioo (0 : ℝ) (1 / 4) × Ioo (1 / 2 : ℝ) 2) :=
    fillGlue.toHomeomorphSourceTarget.trans (eTarget.trans ePolar)
  let _ : ContractibleSpace (Ioo (0 : ℝ) (1 / 4)) :=
    (convex_Ioo 0 (1 / 4)).contractibleSpace (nonempty_Ioo.mpr (by norm_num))
  let _ : ContractibleSpace (Ioo (1 / 2 : ℝ) 2) :=
    (convex_Ioo (1 / 2) 2).contractibleSpace (nonempty_Ioo.mpr (by norm_num))
  obtain ⟨hfinT, hzT, hχT⟩ :=
    eulerChar4_torus_prod_contractible (Ioo (0 : ℝ) (1 / 4) × Ioo (1 / 2 : ℝ) 2)
  have hfinSrc : ∀ i < 5, Module.Finite ℚ (ratHomology ↥fillGlue.source i) :=
    fun i _ ↦ finite_ratHomology_of_homeomorph eSrc.symm (hfinT i)
  have hSrc4 : Limits.IsZero (ratHomology ↥fillGlue.source 4) :=
    isZero_ratHomology_of_homeomorph eSrc.symm (hzT 4 (by omega))
  have hχSrc : eulerChar4 ↥fillGlue.source = 0 :=
    (eulerChar4_eq_of_homeomorph eSrc).trans hχT
  obtain ⟨hfinO, hmv⟩ := eulerChar4_openGlue_of_source_four fillGlue hfinB hfinFill hfinSrc hSrc4
  exact ⟨hfinO, by change eulerChar4 (OpenGlue fillGlue) = 2; linarith⟩

end ConcreteOSpace

/-! ### Section 5: Knot-bar decomposition theorem & discharging `KnotBarSphere.euler` -/

/-- **Iterated open-cover attachment invariance for `eulerChar4`**:
if a space `X` admits an increasing open filtration `W 0 ⊆ W 1 ⊆ ... ⊆ W k = univ` with
`W (j + 1) = W j ∪ P j` where each attached open piece `P j` has `eulerChar4 = 0` and each
overlap `W j ∩ P j` has `eulerChar4 = 0` and `H₄ = 0` (all finite-dimensional in degrees `< 5`),
then `eulerChar4 X = eulerChar4 ↥(W 0)`. -/
theorem eulerChar4_filtration_invariant {X : Type} [TopologicalSpace X] {k : ℕ}
    (W : Fin (k + 1) → Set X) (P : Fin k → Set X)
    (hW0_open : IsOpen (W 0))
    (hP_open : ∀ j : Fin k, IsOpen (P j))
    (hstep : ∀ j : Fin k, W j.succ = W j.castSucc ∪ P j)
    (hfull : W (Fin.last k) = Set.univ)
    (hfin0 : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(W 0) i))
    (hfinP : ∀ j : Fin k, ∀ i < 5, Module.Finite ℚ (ratHomology ↥(P j) i))
    (hfinI : ∀ j : Fin k, ∀ i < 5, Module.Finite ℚ (ratHomology ↥(W j.castSucc ∩ P j) i))
    (hI4 : ∀ j : Fin k, Limits.IsZero (ratHomology ↥(W j.castSucc ∩ P j) 4))
    (hχP : ∀ j : Fin k, eulerChar4 ↥(P j) = 0)
    (hχI : ∀ j : Fin k, eulerChar4 ↥(W j.castSucc ∩ P j) = 0) :
    eulerChar4 X = eulerChar4 ↥(W 0) := by
  have hinv : ∀ m : ℕ, (hm : m ≤ k) →
      IsOpen (W ⟨m, Nat.lt_succ_of_le hm⟩) ∧
        (∀ i < 5, Module.Finite ℚ (ratHomology ↥(W ⟨m, Nat.lt_succ_of_le hm⟩) i)) ∧
        eulerChar4 ↥(W ⟨m, Nat.lt_succ_of_le hm⟩) = eulerChar4 ↥(W 0) := by
    intro m hm
    induction m with
    | zero => exact ⟨hW0_open, hfin0, rfl⟩
    | succ m ih =>
      have hm' : m < k := Nat.lt_of_succ_le hm
      obtain ⟨hWm_open, hfinWm, hχWm⟩ := ih hm'.le
      let j : Fin k := ⟨m, hm'⟩
      have hEq : W ⟨m + 1, Nat.lt_succ_of_le hm⟩ = W j.castSucc ∪ P j := hstep j
      have hopenNext : IsOpen (W ⟨m + 1, Nat.lt_succ_of_le hm⟩) := by
        rw [hEq]; exact hWm_open.union (hP_open j)
      let U : Set ↥(W j.castSucc ∪ P j) := Subtype.val ⁻¹' W j.castSucc
      let V : Set ↥(W j.castSucc ∪ P j) := Subtype.val ⁻¹' P j
      have hU : IsOpen U := hWm_open.preimage continuous_subtypeVal
      have hV : IsOpen V := (hP_open j).preimage continuous_subtypeVal
      have hUV : U ∪ V = Set.univ := eq_univ_of_forall fun x ↦ x.property
      let eU : ↥U ≃ₜ ↥(W j.castSucc) := subtypePreimageHomeomorph subset_union_left
      let eV : ↥V ≃ₜ ↥(P j) := subtypePreimageHomeomorph subset_union_right
      have hIset : U ∩ V = Subtype.val ⁻¹' (W j.castSucc ∩ P j) := rfl
      let eI : ↥(U ∩ V) ≃ₜ ↥(W j.castSucc ∩ P j) :=
        (Homeomorph.setCongr hIset).trans
          (subtypePreimageHomeomorph (inter_subset_left.trans subset_union_left))
      have hfinU : ∀ i < 5, Module.Finite ℚ (ratHomology ↥U i) :=
        fun i hi ↦ finite_ratHomology_of_homeomorph eU.symm (hfinWm i hi)
      have hfinV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥V i) :=
        fun i hi ↦ finite_ratHomology_of_homeomorph eV.symm (hfinP j i hi)
      have hfinUV : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(U ∩ V) i) :=
        fun i hi ↦ finite_ratHomology_of_homeomorph eI.symm (hfinI j i hi)
      have hUV4 : Limits.IsZero (ratHomology ↥(U ∩ V) 4) :=
        isZero_ratHomology_of_homeomorph eI.symm (hI4 j)
      have hmv := eulerChar4_mayerVietoris_of_inter_four hU hV hUV hfinU hfinV hfinUV hUV4
      have hχCast : eulerChar4 ↥(W j.castSucc) = eulerChar4 ↥(W 0) := hχWm
      rw [eulerChar4_eq_of_homeomorph eU, eulerChar4_eq_of_homeomorph eV,
        eulerChar4_eq_of_homeomorph eI, hχP j, hχI j, hχCast] at hmv
      have hfinNext : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(W j.castSucc ∪ P j) i) :=
        fun i hi ↦ mayerVietoris_finite_of_pieces (N := 4) hU hV hUV
          (fun l hl ↦ hfinU l (by omega)) (fun l hl ↦ hfinV l (by omega))
          (fun l hl ↦ hfinUV l (by omega)) i (by omega)
      refine ⟨hopenNext, fun i hi ↦ ?_, ?_⟩
      · rw [hEq]; exact hfinNext i hi
      · rw [hEq]; linarith
  obtain ⟨_, _, hχlast⟩ := hinv k le_rfl
  have eUniv : ↥(W (Fin.last k)) ≃ₜ X :=
    (Homeomorph.setCongr hfull).trans (Homeomorph.Set.univ X)
  rw [← eulerChar4_eq_of_homeomorph eUniv]
  exact hχlast

/-! #### Node I.4: `eulerChar4 X = eulerChar4 W` for pairwise disjoint `TorusCap`s -/

/-- Norm-preserving linear equivalence `E2 ≃ₗᵢ[ℝ] ℂ` identifying the normal disk of a
`TorusCap` with `ℂ`. -/
private def e2LinearIsometryComplex : E2 ≃ₗᵢ[ℝ] ℂ where
  toFun v := ⟨v 0, v 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' _ _ := Complex.ext rfl rfl
  map_smul' _ _ := Complex.ext (by simp) (by simp)
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv z := Complex.ext rfl rfl
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    congr 1
    rw [Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq]

/-- The exterior collar `cap.ι '' {p | 1 < ‖p.2‖}` of a `TorusCap` is homeomorphic to
`T² × (S¹ × (1, ∞))`, hence has `eulerChar4 = 0`, finite `ratHomology`, and `H₄ = 0`. -/
theorem eulerChar4_torusCap_collar {X : ClosedSmooth4} (cap : TorusCap X) :
    (∀ i, Module.Finite ℚ (ratHomology ↥(cap.ι '' {p | 1 < ‖p.2‖}) i)) ∧
      (∀ i ≥ 4, Limits.IsZero (ratHomology ↥(cap.ι '' {p | 1 < ‖p.2‖}) i)) ∧
      eulerChar4 ↥(cap.ι '' {p | 1 < ‖p.2‖}) = 0 := by
  let S : Set ((Circle × Circle) × E2) := {p | 1 < ‖p.2‖}
  have eImg : ↥S ≃ₜ ↥(cap.ι '' S) := cap.isOpenEmbedding.isEmbedding.homeomorphImage S
  let eC : ↥({v : E2 | 1 < ‖v‖}) ≃ₜ ↥({z : ℂ | 1 < ‖z‖}) :=
    e2LinearIsometryComplex.toHomeomorph.subtype fun v ↦ by
      change 1 < ‖v‖ ↔ 1 < ‖e2LinearIsometryComplex v‖
      rw [e2LinearIsometryComplex.norm_map]
  have hS : S = (Set.univ : Set (Circle × Circle)) ×ˢ {v : E2 | 1 < ‖v‖} := by
    ext p; simp [S]
  let eProd : ↥S ≃ₜ Circle × (Circle × ↥({z : ℂ | 1 < ‖z‖})) :=
    (Homeomorph.setCongr hS).trans <|
      ((Homeomorph.Set.prod _ _).trans
        ((Homeomorph.Set.univ _).prodCongr eC)).trans
        (Homeomorph.prodAssoc Circle Circle _)
  obtain ⟨hfinA, hzA, _⟩ := eulerChar4_outerAnnulus (a := 1) zero_le_one
  have hfin1 : ∀ i, Module.Finite ℚ (ratHomology (Circle × ↥({z : ℂ | 1 < ‖z‖})) i) := fun i ↦
    finite_ratHomology_circle_prod (fun j _ ↦ hfinA j) i le_rfl
  have hz1 : ∀ i ≥ 3, Limits.IsZero (ratHomology (Circle × ↥({z : ℂ | 1 < ‖z‖})) i) :=
    fun i hi ↦ by
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 3 := ⟨i - 3, by omega⟩
      exact isZero_ratHomology_circle_prod_succ (n + 2)
        (hzA (n + 3) (by omega)) (hzA (n + 2) (by omega))
  have hfin2 : ∀ i, Module.Finite ℚ (ratHomology (Circle × (Circle × ↥({z : ℂ | 1 < ‖z‖}))) i) :=
    fun i ↦ finite_ratHomology_circle_prod (fun j _ ↦ hfin1 j) i le_rfl
  have hz2 : ∀ i ≥ 4, Limits.IsZero (ratHomology (Circle × (Circle × ↥({z : ℂ | 1 < ‖z‖}))) i) :=
    fun i hi ↦ by
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 4 := ⟨i - 4, by omega⟩
      exact isZero_ratHomology_circle_prod_succ (n + 3)
        (hz1 (n + 4) (by omega)) (hz1 (n + 3) (by omega))
  have hχ2 : eulerChar4 (Circle × (Circle × ↥({z : ℂ | 1 < ‖z‖}))) = 0 :=
    eulerChar4_circle_circle_prod (fun i _ ↦ hfinA i) (hzA 3 (by omega)) (hzA 4 (by omega))
  let e := eImg.symm.trans eProd
  exact ⟨fun i ↦ finite_ratHomology_of_homeomorph e.symm (hfin2 i),
    fun i hi ↦ isZero_ratHomology_of_homeomorph e.symm (hz2 i hi),
    (eulerChar4_eq_of_homeomorph e).trans hχ2⟩

/-- **Node I.4 (`χ(X) = χ(W)`)**: for any closed smooth four-manifold `X` and finitely many
pairwise disjoint torus caps `cap : Fin m → TorusCap X`, the exterior
`W = (⋃ j, (cap j).closedDisk)ᶜ` has the same `eulerChar4` as `X`. -/
theorem eulerChar4_eq_exterior_of_torusCaps {m : ℕ} (X : ClosedSmooth4)
    (cap : Fin m → TorusCap X)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (cap i).ι) (Set.range (cap j).ι))
    (hfinW : ∀ i < 5, Module.Finite ℚ (ratHomology ↥((⋃ j, (cap j).closedDisk)ᶜ) i)) :
    eulerChar4 X = eulerChar4 ↥((⋃ j, (cap j).closedDisk)ᶜ) := by
  let W : Set X := (⋃ j, (cap j).closedDisk)ᶜ
  let U : Set X := ⋃ j, Set.range (cap j).ι
  have hclosed (j : Fin m) : IsClosed (cap j).closedDisk := by
    have hcomp : IsCompact ({p : (Circle × Circle) × E2 | ‖p.2‖ ≤ 1}) := by
      have hset : {p : (Circle × Circle) × E2 | ‖p.2‖ ≤ 1} =
          (Set.univ : Set (Circle × Circle)) ×ˢ Metric.closedBall (0 : E2) 1 := by
        ext p; simp [Metric.mem_closedBall, dist_zero_right]
      rw [hset]
      exact isCompact_univ.prod (isCompact_closedBall 0 1)
    exact (hcomp.image (cap j).smooth.continuous).isClosed
  have hW_open : IsOpen W := (isClosed_iUnion_of_finite hclosed).isOpen_compl
  have hU_open : IsOpen U := isOpen_iUnion fun j ↦ (cap j).isOpenEmbedding.isOpen_range
  have hWU : W ∪ U = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ ⋃ j, (cap j).closedDisk
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion_of_mem j ((cap j).closedDisk_subset_range hj))
    · exact Or.inl hx
  have hInter : W ∩ U = ⋃ j, (cap j).ι '' {p | 1 < ‖p.2‖} := by
    ext x
    simp only [W, U, mem_inter_iff, mem_compl_iff, mem_iUnion]
    constructor
    · rintro ⟨hxW, j, p, rfl⟩
      refine ⟨j, p, ?_, rfl⟩
      by_contra hle
      exact hxW ⟨j, p, show ‖p.2‖ ≤ 1 from not_lt.mp hle, rfl⟩
    · rintro ⟨j, p, hp, rfl⟩
      refine ⟨?_, j, p, rfl⟩
      rintro ⟨k, q, hq, heq⟩
      have hjk : j = k := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj j k hne) ⟨p, rfl⟩ ⟨q, heq⟩
      subst hjk
      have hpq : q = p := (cap j).injective heq
      subst hpq
      exact not_lt_of_ge (show ‖q.2‖ ≤ 1 from hq) (show 1 < ‖q.2‖ from hp)
  have hOpenCollar (j : Fin m) : IsOpen ((cap j).ι '' {p | 1 < ‖p.2‖}) :=
    (cap j).isOpenEmbedding.isOpenMap _
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
  have hDisjCollar : Pairwise fun i j ↦
      Disjoint ((cap i).ι '' {p | 1 < ‖p.2‖}) ((cap j).ι '' {p | 1 < ‖p.2‖}) :=
    fun i j hij ↦ (hdisj i j hij).mono (image_subset_range _ _) (image_subset_range _ _)
  obtain ⟨hfinU, hχU⟩ := eulerChar4_finite_disjointUnion (fun j ↦ Set.range (cap j).ι)
    (fun j ↦ (cap j).isOpenEmbedding.isOpen_range) hdisj
    (fun j i _ ↦ (eulerChar4_torusCap (cap j)).1 i)
  have hχU0 : eulerChar4 ↥U = 0 := by
    rw [hχU]
    exact Finset.sum_eq_zero fun j _ ↦ (eulerChar4_torusCap (cap j)).2.2
  obtain ⟨hfinI', hχI'⟩ := eulerChar4_finite_disjointUnion
    (fun j ↦ (cap j).ι '' {p | 1 < ‖p.2‖}) hOpenCollar hDisjCollar
    (fun j i _ ↦ (eulerChar4_torusCap_collar (cap j)).1 i)
  have hχI0 : eulerChar4 ↥(W ∩ U) = 0 := by
    rw [eulerChar4_eq_of_homeomorph (Homeomorph.setCongr hInter), hχI']
    exact Finset.sum_eq_zero fun j _ ↦ (eulerChar4_torusCap_collar (cap j)).2.2
  have hfinI : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(W ∩ U) i) := fun i hi ↦
    finite_ratHomology_of_homeomorph (Homeomorph.setCongr hInter.symm) (hfinI' i hi)
  have hmv := eulerChar4_mayerVietoris_closedSmooth4 X hW_open hU_open hWU hfinW hfinU hfinI
  rw [hχU0, hχI0] at hmv
  linarith

/-- A **knot-bar Euler cover** of a closed smooth four-manifold `X` (Paper X, Section 2, C6):
an open-cover filtration `O = W₀ ⊆ W₁ ⊆ ... ⊆ W_k = X` starting from a core `O` with
`eulerChar4 O = 2` (such as `KnotBar.OSpace`), where each successive attached piece (bar or cap)
carries a `Circle` factor with `H₄ = 0` on its cofactor, and each pairwise attachment overlap is
a finite disjoint union of `Circle`-factor collars with `H₄ = 0` on each cofactor. -/
structure KnotBarEulerCover (X : ClosedSmooth4) where
  /-- Number of bar/cap attachments added to the core `O`. -/
  numPieces : ℕ
  /-- The increasing filtration of open subsets from `W 0 = O` to `W (last) = univ`. -/
  stage : Fin (numPieces + 1) → Set X
  /-- The open pieces (handle bars, cable bar, polygon caps) attached at each stage. -/
  piece : Fin numPieces → Set X
  stage_zero_open : IsOpen (stage 0)
  piece_open : ∀ j : Fin numPieces, IsOpen (piece j)
  stage_succ : ∀ j : Fin numPieces, stage j.succ = stage j.castSucc ∪ piece j
  stage_last : stage (Fin.last numPieces) = Set.univ
  /-- The core `O = stage 0` has finite `ratHomology` in degrees `< 5` and `eulerChar4 O = 2`
  (discharged for `KnotBar.OSpace` by `eulerChar4_oSpace`). -/
  core_finite : ∀ i < 5, Module.Finite ℚ (ratHomology ↥(stage 0) i)
  core_euler : eulerChar4 ↥(stage 0) = 2
  /-- Each attached piece carries a `Circle` factor `piece j ≃ₕ Circle × H_j` with `H₄(H_j) = 0`. -/
  pieceFactor : Fin numPieces → Type
  [pieceFactorTop : ∀ j, TopologicalSpace (pieceFactor j)]
  /-- Homotopy equivalence identifying piece `j` with `Circle × pieceFactor j`. -/
  pieceEquiv : ∀ j, ContinuousMap.HomotopyEquiv ↥(piece j) (Circle × pieceFactor j)
  pieceFactor_finite : ∀ j, ∀ i < 5, Module.Finite ℚ (ratHomology (pieceFactor j) i)
  pieceFactor_four : ∀ j, Limits.IsZero (ratHomology (pieceFactor j) 4)
  /-- Number of disjoint open collar components in the overlap `stage j ∩ piece j`
  (e.g., two `S¹ × pants` collars for a handle bar, two solid-torus collars for cable bar `67`,
  or one `T² × (S¹ × (1, ∞))` collar for a cap). -/
  overlapComponents : Fin numPieces → ℕ
  /-- The `r`-th open collar component of the overlap `stage j ∩ piece j`. -/
  overlapPart : ∀ j, Fin (overlapComponents j) → Set ↥(stage j.castSucc ∩ piece j)
  overlapPart_open : ∀ j r, IsOpen (overlapPart j r)
  overlapPart_disjoint : ∀ j, Pairwise fun r s ↦ Disjoint (overlapPart j r) (overlapPart j s)
  overlapPart_cover : ∀ j, (⋃ r, overlapPart j r) = Set.univ
  /-- The co-factor space `S_{j, r}` with `H₃ = H₄ = 0` for the `r`-th overlap component. -/
  overlapFactor : ∀ j, Fin (overlapComponents j) → Type
  [overlapFactorTop : ∀ j r, TopologicalSpace (overlapFactor j r)]
  /-- Homotopy equivalence identifying the `r`-th overlap component with `Circle × S_{j, r}`. -/
  overlapEquiv : ∀ j r,
    ContinuousMap.HomotopyEquiv ↥(overlapPart j r) (Circle × overlapFactor j r)
  overlapFactor_finite : ∀ j r, ∀ i < 5, Module.Finite ℚ (ratHomology (overlapFactor j r) i)
  overlapFactor_four : ∀ j r, Limits.IsZero (ratHomology (overlapFactor j r) 4)
  overlapFactor_three : ∀ j r, Limits.IsZero (ratHomology (overlapFactor j r) 3)

attribute [instance] KnotBarEulerCover.pieceFactorTop KnotBarEulerCover.overlapFactorTop

/-- **Knot-bar decomposition theorem** (C6 / I.4 / Proposition 2.3):
any closed smooth four-manifold `X` admitting a `KnotBarEulerCover` satisfies `eulerChar4 X = 2`,
directly discharging `KnotBarSphere.euler`. -/
theorem KnotBarEulerCover.eulerChar4_eq_two {X : ClosedSmooth4} (D : KnotBarEulerCover X) :
    eulerChar4 X = 2 := by
  have hfinP : ∀ j, ∀ i < 5, Module.Finite ℚ (ratHomology ↥(D.piece j) i) := fun j i hi ↦
    finite_ratHomology_of_homotopyEquiv (D.pieceEquiv j).symm
      (finite_ratHomology_circle_prod (N := 4)
        (fun l hl ↦ D.pieceFactor_finite j l (by omega)) i (by omega))
  have hχP : ∀ j, eulerChar4 ↥(D.piece j) = 0 := fun j ↦
    (eulerChar4_eq_of_homotopyEquiv (D.pieceEquiv j)).trans
      (eulerChar4_circle_prod (D.pieceFactor_finite j) (D.pieceFactor_four j))
  have hOverlap (j : Fin D.numPieces) :
      (∀ i < 5, Module.Finite ℚ (ratHomology ↥(D.stage j.castSucc ∩ D.piece j) i)) ∧
        Limits.IsZero (ratHomology ↥(D.stage j.castSucc ∩ D.piece j) 4) ∧
        eulerChar4 ↥(D.stage j.castSucc ∩ D.piece j) = 0 := by
    have hfinPart (r : Fin (D.overlapComponents j)) (i : ℕ) (hi : i < 5) :
        Module.Finite ℚ (ratHomology ↥(D.overlapPart j r) i) :=
      finite_ratHomology_of_homotopyEquiv (D.overlapEquiv j r).symm
        (finite_ratHomology_circle_prod (N := 4)
          (fun l hl ↦ D.overlapFactor_finite j r l (by omega)) i (by omega))
    have hzPart4 (r : Fin (D.overlapComponents j)) :
        Limits.IsZero (ratHomology ↥(D.overlapPart j r) 4) :=
      isZero_ratHomology_of_homotopyEquiv (D.overlapEquiv j r).symm
        (isZero_ratHomology_circle_prod_succ 3 (D.overlapFactor_four j r)
          (D.overlapFactor_three j r))
    have hχPart (r : Fin (D.overlapComponents j)) :
        eulerChar4 ↥(D.overlapPart j r) = 0 :=
      (eulerChar4_eq_of_homotopyEquiv (D.overlapEquiv j r)).trans
        (eulerChar4_circle_prod (D.overlapFactor_finite j r) (D.overlapFactor_four j r))
    obtain ⟨hfinU, hχU⟩ := eulerChar4_finite_disjointUnion (D.overlapPart j)
      (D.overlapPart_open j) (D.overlapPart_disjoint j) hfinPart
    have hzU4 : Limits.IsZero (ratHomology ↥(⋃ r, D.overlapPart j r) 4) :=
      isZero_ratHomology_finite_disjointUnion (D.overlapPart j)
        (D.overlapPart_open j) (D.overlapPart_disjoint j) hzPart4
    have eU : ↥(⋃ r, D.overlapPart j r) ≃ₜ ↥(D.stage j.castSucc ∩ D.piece j) :=
      (Homeomorph.setCongr (D.overlapPart_cover j)).trans (Homeomorph.Set.univ _)
    refine ⟨fun i hi ↦ finite_ratHomology_of_homeomorph eU (hfinU i hi),
      isZero_ratHomology_of_homeomorph eU hzU4, ?_⟩
    rw [← eulerChar4_eq_of_homeomorph eU, hχU]
    exact Finset.sum_eq_zero fun r _ ↦ hχPart r
  rw [eulerChar4_filtration_invariant D.stage D.piece D.stage_zero_open D.piece_open
    D.stage_succ D.stage_last D.core_finite hfinP
    (fun j ↦ (hOverlap j).1) (fun j ↦ (hOverlap j).2.1) hχP (fun j ↦ (hOverlap j).2.2),
    D.core_euler]

/-- Combining `KnotBarEulerCover.eulerChar4_eq_two` with homotopy-sphere recognition
(Paper X, Proposition 2.3): any simply connected closed smooth four-manifold admitting a
`KnotBarEulerCover` is homotopy equivalent to `S⁴`. -/
theorem KnotBarEulerCover.homotopyEquiv_sphere {X : ClosedSmooth4} [SimplyConnectedSpace X]
    (D : KnotBarEulerCover X) :
    Nonempty (ContinuousMap.HomotopyEquiv X S4) :=
  homotopyEquiv_sphere_of_simplyConnected_of_eulerChar X D.eulerChar4_eq_two

/-! ### Section 6: Bridge with `AugmentedSingular.HasEulerCharacteristic` -/

/-- For any closed smooth four-manifold `X`, `AugmentedSingular.HasEulerCharacteristic ℚ X e`
implies `eulerChar4 X = e`, connecting open-cover `HasEulerCharacteristic` proofs directly to
`KnotBarSphere.euler`. -/
theorem eulerChar4_eq_of_hasEulerCharacteristic (X : ClosedSmooth4) {e : ℤ}
    (h : AugmentedSingular.HasEulerCharacteristic ℚ X e) :
    eulerChar4 X = e := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E4 X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let A := AugmentedSingular.chain ℚ X
  have hV : ∀ i ≥ 6, A.Vanishes i := by
    intro i hi
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 2 := ⟨i - 2, by omega⟩
    exact AugmentedComplex.vanishes_iff.mpr
      ((HomotopySphere.isZero_singularHomology_iff ℚ X (n + 1)).mp
        ((ratHomology_finite X (n + 1)).2 (by omega)))
  have h' : A.HasEulerCharacteristic (1 - e) := h
  have hsum := AugmentedComplex.HasEulerCharacteristic.unique
    (AugmentedComplex.HasEulerCharacteristic.of_vanishing_above (n := 5) hV h'.finite) h'
  have hz (i : ℕ) (hv : A.Vanishes i) : Module.finrank ℚ (A.H i) = 0 := by
    have := AugmentedComplex.vanishes_iff.mp hv
    exact Module.finrank_zero_of_subsingleton
  have h0 : Module.finrank ℚ (ratHomology X 0) = 1 :=
    finrank_ratHomology_zero_of_pathConnected X
  have hR (n : ℕ) :
      Module.finrank ℚ (A.H (n + 2)) = Module.finrank ℚ (ratHomology X (n + 1)) :=
    (HomotopySphere.singularHomologyEquiv ℚ X (n + 1)).finrank_eq.symm
  have hs : A.partialEulerSum 5 = 1 - eulerChar4 X := by
    norm_num [AugmentedComplex.partialEulerSum,
      hz 0 AugmentedSingular.Suspension.vanishes_augmentation_of_nonempty,
      hz 1 AugmentedSingular.Paths.vanishes_reduced_zero,
      eulerChar4, Finset.sum_range_succ, h0, hR 0, hR 1, hR 2, hR 3]
    ring
  omega

end

end ExoticS4.EulerCharacteristic
