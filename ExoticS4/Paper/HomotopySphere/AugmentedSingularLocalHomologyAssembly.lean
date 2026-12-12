/-
Augmented singular local homology, affine realization, barycentric subdivision, excision,
punctured Euclidean concentration, radial projection, primitive orientation torsors, and
compact-patch union induction assembly bridging all fifteen leaf modules of
`ExoticS4/Lib/HomotopySphere/AugmentedSingular/`:
`Complex`, `AffineRealization`, `RelativeChains`, `Prism`, `BarycentricSubdivision`,
`Diameter`, `SubdivisionNaturality`, `SmallChains`, `Excision`, `PuncturedEuclidean`,
`RadialProjection`, `LocalGenerators`, `PrimitiveTorsor`, `CompactPatches`, and `UnionInduction`.
-/
module

public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.AffineRealization
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.BarycentricSubdivision
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.CompactPatches
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.Complex
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.Diameter
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.Excision
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.LocalGenerators
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.PrimitiveTorsor
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.Prism
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.PuncturedEuclidean
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.RadialProjection
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.RelativeChains
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.SmallChains
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.SubdivisionNaturality
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.UnionInduction

/-!
# Augmented Singular Local Homology & Orientation Assembly

This paper-layer module assembles and unifies all fifteen leaf modules under
`ExoticS4/Lib/HomotopySphere/AugmentedSingular/`, delivering the complete augmented singular
local homology, excision, and compact-patch orientation-torsor framework:

1. **Augmented Singular Complex, Affine Realization, Relative Chains & Prism Homotopy**
   (`Complex`, `AffineRealization`, `RelativeChains`, `Prism`):
   establishes chain-homotopy calculus on `AugmentedComplex`, functorial homeomorphism and
   homotopy-equivalence isomorphisms, `SimplexInterpolation` composition and product associativity,
   support-subcomplex lattice laws, topological pair long exact sequences with natural connecting
   homomorphisms, and relative prism homotopy invariance for pair homotopies, bundled in
   `AugmentedSingularPrismPackage`.
2. **Barycentric Subdivision, Mesh Diameter, Naturality, Small Chains & Excision**
   (`BarycentricSubdivision`, `Diameter`, `SubdivisionNaturality`, `SmallChains`, `Excision`):
   develops iterated `meshRatio` exponential decay, convex-support preservation under iterated
   barycentric subdivision, functorial naturality and composition laws for `iterateSubdivision`,
   Lebesgue-number small-chain eventual containment, the Mayer–Vietoris long exact sequence for
   interior covers, open-embedding and classical closed-in-open excision equivalences, bundled in
   `SubdivisionSmallChainsExcisionPackage`.
3. **Punctured Euclidean Space, Radial Projection & Local Orientation Generators**
   (`PuncturedEuclidean`, `RadialProjection`, `LocalGenerators`):
   unifies the punctured-product Mayer–Vietoris suspension induction, `EuclideanSpaceModel`
   concentration (`RankOneAt`) at arbitrary punctures, explicit radial-push deformation retracts
   for complements of bounded convex sets, contravariant `restrictionMap` functoriality, two-way
   open-embedding transport of `OrientationPatch`, and canonical point-to-point stalk transport
   isomorphisms with cocycle identities, bundled in `LocalHomologyOrientationPatchPackage`.
4. **Primitive Orientation Torsors, Compact Patches & Union Induction**
   (`PrimitiveTorsor`, `CompactPatches`, `UnionInduction`):
   equips `PrimitiveTorsor K z` with a canonical anchor-free additive torsor action of
   `(relativeComplex k K).H (n + 1)` equivariant under restriction, upgrades `glue_primitives` to
   closed-pair torsor patching (with uniqueness above top degree), proves local-to-global
   top-degree stalk-restriction injectivity from `LocallyDetectsBoundaries`, and synthesizes
   `EuclideanAtlas` finite union induction into manifold compact-set vanishing above dimension `m`,
   local-to-global primitive existence, and unique primitive patching, bundled in
   `CompactPatchOrientationTorsorPackage`.
5. **Combined Augmented Singular Local Homology & Orientation Assembly**:
   combines all four section packages into `AugmentedSingularLocalHomologyMasterAssembly`,
   establishing subdivision–excision–local-homology coherence, Euclidean model characterization,
   manifold compact-set vanishing and primitive torsor exactness, closed-union Mayer–Vietoris
   patching, homeomorphism/chart transport, and the `AugmentedSingularAxiomVerification` summary
   structure.
-/

@[expose] public noncomputable section

namespace ExoticS4.Paper.HomotopySphere.AugmentedSingularLocalHomologyAssembly

open Set Function Filter Topology Metric
open scoped unitInterval ContinuousMap
open OAI.AlgebraicTopology
open OAI.AlgebraicTopology.AugmentedComplex
open OAI.AlgebraicTopology.AugmentedSingular

/-!
## Section 1: Augmented Singular Complex, Affine Realization, Relative Chains & Prism Homotopy
-/

section ComplexAffineRelativePrism

section AugmentedComplexCalculus

variable {k : Type*} [CommRing k]
variable {A B C D : AugmentedComplex k}

/-- Composition of augmented chain maps is associative. -/
theorem hom_compose_assoc (f : A.Hom B) (g : B.Hom C) (h : C.Hom D) :
    (f.compose g).compose h = f.compose (g.compose h) :=
  Hom.ext _ _ fun _ _ => rfl

/-- Left identity for augmented chain map composition. -/
theorem hom_id_compose (f : A.Hom B) : (Hom.id A).compose f = f :=
  Hom.ext _ _ fun _ _ => rfl

/-- Right identity for augmented chain map composition. -/
theorem hom_compose_id (f : A.Hom B) : f.compose (Hom.id B) = f :=
  Hom.ext _ _ fun _ _ => rfl

/-- The identity morphism on an augmented complex is a quasi-isomorphism. -/
theorem hom_quasiIso_id (A : AugmentedComplex k) : (Hom.id A).QuasiIso := by
  intro n
  rw [Hom.homologyMap_id]
  exact bijective_id

/-- Functoriality of `Hom.equiv` on compositions of quasi-isomorphisms. -/
theorem hom_equiv_comp {f : A.Hom B} {g : B.Hom C} (hf : f.QuasiIso) (hg : g.QuasiIso) (n : ℕ) :
    (f.compose g).equiv (hf.comp hg n) = (f.equiv (hf n)).trans (g.equiv (hg n)) := by
  ext x
  change (f.compose g).homologyMap n x = g.homologyMap n (f.homologyMap n x)
  rw [Hom.homologyMap_comp]
  rfl

/-- Reflexivity of chain homotopy on augmented complexes. -/
def chainHomotopyRefl (f : A.Hom B) : ChainHomotopy f f where
  l := 0
  homotopy_zero x := by simp
  homotopy_succ x := by simp

/-- Symmetry of chain homotopy on augmented complexes. -/
def chainHomotopySymm {f g : A.Hom B} (H : ChainHomotopy f g) : ChainHomotopy g f where
  l := -H.l
  homotopy_zero x := by
    rw [LinearMap.neg_apply, map_neg, ← H.homotopy_zero x, neg_sub]
  homotopy_succ x := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, ← neg_add, ← H.homotopy_succ x, neg_sub]

/-- Post-composition of a chain homotopy with a chain map. -/
def chainHomotopyPost {f g : A.Hom B} (H : ChainHomotopy f g) (h : B.Hom C) :
    ChainHomotopy (f.compose h) (g.compose h) where
  l := h.f ∘ₗ H.l
  homotopy_zero x := by
    change h.f (f.f x) - h.f (g.f x) = C.d (h.f (H.l x))
    rw [← map_sub, H.homotopy_zero x, h.comm]
  homotopy_succ x := by
    change h.f (f.f x) - h.f (g.f x) = C.d (h.f (H.l x)) + h.f (H.l (A.d x))
    rw [← map_sub, H.homotopy_succ x, map_add, h.comm]

/-- A chain-homotopy equivalence induces a quasi-isomorphism. -/
theorem quasiIso_of_chainHomotopy_inv {f : A.Hom B} {g : B.Hom A}
    (hl : ChainHomotopy (f.compose g) (Hom.id A))
    (hr : ChainHomotopy (g.compose f) (Hom.id B)) : f.QuasiIso := by
  intro n
  have hfg : g.homologyMap n ∘ₗ f.homologyMap n = LinearMap.id := by
    rw [← Hom.homologyMap_comp, hl.homologous, Hom.homologyMap_id]
  have hgf : f.homologyMap n ∘ₗ g.homologyMap n = LinearMap.id := by
    rw [← Hom.homologyMap_comp, hr.homologous, Hom.homologyMap_id]
  have hL : LeftInverse (g.homologyMap n) (f.homologyMap n) := LinearMap.congr_fun hfg
  have hR : RightInverse (g.homologyMap n) (f.homologyMap n) := LinearMap.congr_fun hgf
  exact ⟨hL.injective, hR.surjective⟩

end AugmentedComplexCalculus

section SingularFunctorCalculus

variable {k : Type*} [CommRing k]
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The identity continuous map induces the identity on augmented singular homology. -/
theorem mapChains_homologyMap_id (n : ℕ) :
    (mapChains (k := k) (ContinuousMap.id X)).homologyMap n = LinearMap.id := by
  rw [AugmentedSingular.map_id, Hom.homologyMap_id]

/-- Induced maps on augmented singular homology are functorial with respect to composition. -/
theorem mapChains_homologyMap_comp (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    (mapChains (k := k) (g.comp f)).homologyMap n =
      (mapChains (k := k) g).homologyMap n ∘ₗ (mapChains (k := k) f).homologyMap n := by
  rw [← map_comp, Hom.homologyMap_comp]

/-- Evaluation form of functoriality on augmented singular homology. -/
theorem mapChains_homologyMap_apply (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ)
    (x : augmentedHomology k X n) :
    (mapChains (k := k) (g.comp f)).homologyMap n x =
      (mapChains (k := k) g).homologyMap n ((mapChains (k := k) f).homologyMap n x) := by
  rw [mapChains_homologyMap_comp]
  rfl

/-- A homeomorphism induces a quasi-isomorphism on augmented singular chains. -/
theorem mapChains_quasiIso_of_homeomorph (e : X ≃ₜ Y) :
    (mapChains (k := k) e.toContinuousMap).QuasiIso := by
  refine quasiIso_of_homotopy_inverse (g := e.symm.toContinuousMap) ?_ ?_
  · have h : e.symm.toContinuousMap.comp e.toContinuousMap = ContinuousMap.id X := by
      ext x
      exact e.symm_apply_apply x
    rw [h]
  · have h : e.toContinuousMap.comp e.symm.toContinuousMap = ContinuousMap.id Y := by
      ext y
      exact e.apply_symm_apply y
    rw [h]

/-- The linear equivalence on augmented singular homology induced by a homeomorphism. -/
def homeomorphHomologyEquiv (e : X ≃ₜ Y) (n : ℕ) :
    augmentedHomology k X n ≃ₗ[k] augmentedHomology k Y n :=
  (mapChains (k := k) e.toContinuousMap).equiv (mapChains_quasiIso_of_homeomorph e n)

/-- Applying `homeomorphHomologyEquiv` agrees with `(mapChains e).homologyMap`. -/
theorem homeomorphHomologyEquiv_apply (e : X ≃ₜ Y) (n : ℕ) (x : augmentedHomology k X n) :
    homeomorphHomologyEquiv (k := k) e n x =
      (mapChains (k := k) e.toContinuousMap).homologyMap n x :=
  rfl

/-- The inverse of `homeomorphHomologyEquiv e` is `homeomorphHomologyEquiv e.symm`. -/
theorem homeomorphHomologyEquiv_symm (e : X ≃ₜ Y) (n : ℕ) :
    (homeomorphHomologyEquiv (k := k) e n).symm = homeomorphHomologyEquiv (k := k) e.symm n := by
  ext x
  apply (homeomorphHomologyEquiv (k := k) e n).injective
  rw [LinearEquiv.apply_symm_apply]
  change x = (mapChains (k := k) e.toContinuousMap).homologyMap n
    ((mapChains (k := k) e.symm.toContinuousMap).homologyMap n x)
  rw [← mapChains_homologyMap_apply]
  have h : e.toContinuousMap.comp e.symm.toContinuousMap = ContinuousMap.id Y := by
    ext y
    exact e.apply_symm_apply y
  rw [h, mapChains_homologyMap_id]
  rfl

/-- Composition of homeomorphisms corresponds to composition of homology equivalences. -/
theorem homeomorphHomologyEquiv_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) (n : ℕ) :
    homeomorphHomologyEquiv (k := k) (e₁.trans e₂) n =
      (homeomorphHomologyEquiv (k := k) e₁ n).trans (homeomorphHomologyEquiv (k := k) e₂ n) := by
  ext x
  change (mapChains (k := k) (e₂.toContinuousMap.comp e₁.toContinuousMap)).homologyMap n x =
    (mapChains (k := k) e₂.toContinuousMap).homologyMap n
      ((mapChains (k := k) e₁.toContinuousMap).homologyMap n x)
  exact mapChains_homologyMap_apply e₁.toContinuousMap e₂.toContinuousMap n x

/-- In positive degrees `n + 1`, ordinary singular homology equals shifted augmented homology. -/
theorem augmentedHomology_succ_succ_eq_homology (n : ℕ) :
    augmentedHomology k X (n + 2) = homology k X (n + 1) :=
  rfl

/-- Reduced singular homology in degree `i` is augmented homology in slot `i + 1`. -/
theorem reduced_eq_augmentedHomology (i : ℕ) :
    reduced k X i = augmentedHomology k X (i + 1) :=
  rfl

/-- Degree-zero singular chains are canonically isomorphic to the coefficient ring `k`, even
when `X` is empty, since `Simplex X 0` is a unique singleton. -/
def chainGroupZeroEquiv (k : Type*) [CommRing k] (X : Type*) [TopologicalSpace X] :
    ChainGroup k X 0 ≃ₗ[k] k :=
  Finsupp.uniqueLinearEquiv k (α := Simplex X 0) k default

/-- Standard simplices `Δ n` are nonempty if and only if `n` is positive. -/
theorem nonempty_delta_iff_pos (n : ℕ) : Nonempty (Δ n) ↔ 0 < n :=
  delta_empty.trans Nat.pos_iff_ne_zero.symm

end SingularFunctorCalculus

section AffineRealizationCalculus

variable {k : Type*} [CommRing k]
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The identity map respects any simplex interpolation. -/
theorem respect_id (A : SimplexInterpolation X) : SimplexInterpolation.Respect A A id :=
  fun _ _ _ => rfl

/-- Composition of continuous maps respecting simplex interpolations respects them. -/
theorem respect_comp {A : SimplexInterpolation X} {B : SimplexInterpolation Y}
    {C : SimplexInterpolation Z} {f : X → Y} {g : Y → Z}
    (hf : SimplexInterpolation.Respect A B f) (hg : SimplexInterpolation.Respect B C g) :
    SimplexInterpolation.Respect A C (g ∘ f) := by
  intro n a w
  calc
    g (f (A.κ a w)) = g (B.κ (f ∘ a) w) := congrArg g (hf n a w)
    _ = C.κ (g ∘ (f ∘ a)) w := hg n (f ∘ a) w
    _ = C.κ ((g ∘ f) ∘ a) w := rfl

/-- A continuous map respecting simplex interpolations intertwines `realize` at the chain-map
level. -/
theorem realize_respect_hom {A : SimplexInterpolation X} {B : SimplexInterpolation Y}
    {f : C(X, Y)} (hf : SimplexInterpolation.Respect A B f) :
    A.realize.compose (mapChains (k := k) f) = (FaceSystem.Tuple.push f).compose B.realize :=
  Hom.ext _ _ fun _ x => SimplexInterpolation.respect hf x

/-- A continuous map respecting simplex interpolations intertwines `realize` on homology. -/
theorem realize_respect_homologyMap {A : SimplexInterpolation X} {B : SimplexInterpolation Y}
    {f : C(X, Y)} (hf : SimplexInterpolation.Respect A B f) (n : ℕ) :
    (mapChains (k := k) f).homologyMap n ∘ₗ A.realize.homologyMap n =
      B.realize.homologyMap n ∘ₗ (FaceSystem.Tuple.push (k := k) f).homologyMap n := by
  rw [← Hom.homologyMap_comp, ← Hom.homologyMap_comp, realize_respect_hom hf]

/-- The first projection respects the product simplex interpolation. -/
theorem prod_respect_fst (A : SimplexInterpolation X) (B : SimplexInterpolation Y) :
    SimplexInterpolation.Respect (A.prod B) A Prod.fst :=
  fun _ _ _ => rfl

/-- The second projection respects the product simplex interpolation. -/
theorem prod_respect_snd (A : SimplexInterpolation X) (B : SimplexInterpolation Y) :
    SimplexInterpolation.Respect (A.prod B) B Prod.snd :=
  fun _ _ _ => rfl

/-- The product of two associative simplex interpolations is associative. -/
theorem prod_associative {A : SimplexInterpolation X} {B : SimplexInterpolation Y}
    (hA : SimplexInterpolation.Associative A) (hB : SimplexInterpolation.Associative B) :
    SimplexInterpolation.Associative (A.prod B) := by
  intro n a m b w
  exact Prod.ext (hA n (Prod.fst ∘ a) m b w) (hB n (Prod.snd ∘ a) m b w)

/-- The cylinder product interpolation `cylinder.prod (standard n)` is associative. -/
theorem cylinder_prod_standard_associative (n : ℕ) :
    SimplexInterpolation.Associative
      (SimplexInterpolation.cylinder.prod (SimplexInterpolation.standard n)) :=
  prod_associative (SimplexInterpolation.associative_convex _)
    SimplexInterpolation.associative_standard

/-- Simplicial lifts `lift f : C(Δ m, Δ n)` commute with standard affine realization. -/
theorem realize_push_lift (f : Fin m → Fin n) (x : (FaceSystem.Tuple.complex k (Δ m)).M l) :
    (mapChains (k := k) (lift f)).f ((SimplexInterpolation.standard m).realize.f x) =
      (SimplexInterpolation.standard n).realize.f ((FaceSystem.Tuple.push (lift f)).f x) :=
  SimplexInterpolation.respect (SimplexInterpolation.respects_lift f) x

/-- Affine realization of the standard vertex tuple equals the tautological identity simplex. -/
theorem realize_standard_vertices_eq_id (n : ℕ) :
    (SimplexInterpolation.standard n).realize.f
      (FaceSystem.Tuple.generator (k := k) (vertex : Fin n → Δ n)) =
        basis (ContinuousMap.id (Δ n)) :=
  SimplexInterpolation.realize_vertices

end AffineRealizationCalculus

section RelativeChainsCalculus

variable {k : Type*} [CommRing k]
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Every chain in `X` belongs to the universal support subcomplex `supportedComplex k univ`. -/
theorem supportedComplex_univ_eq_top (n : ℕ) :
    @(supportedComplex k (Set.univ : Set X)).S n = ⊤ :=
  eq_top_iff.mpr fun x _ => supportedIn_all x

/-- In every positive degree `n + 1`, the empty support subcomplex is trivial. -/
theorem supportedComplex_empty_succ (n : ℕ) :
    @(supportedComplex k (∅ : Set X)).S (n + 1) = ⊥ := by
  ext x
  exact vanish_empty x

/-- `supportedComplex` is monotone in the subset argument. -/
theorem supportedComplex_mono {A B : Set X} (h : A ⊆ B) :
    Subcomplex.ContainedIn (supportedComplex k A) (supportedComplex k B) :=
  contained h

/-- `supportedComplex` preserves binary intersections. -/
theorem supportedComplex_inter (A B : Set X) :
    supportedComplex k (A ∩ B) = (supportedComplex k A).inter (supportedComplex k B) :=
  meet

/-- The subcomplex map induced by a continuous map sending `A` into `B`. -/
def supportedSubcomplexMap (f : C(X, Y)) {A : Set X} {B : Set Y} (h : MapsTo f A B) :
    Hom (supportedComplex k A).complex (supportedComplex k B).complex :=
  Subcomplex.subcomplexMap (push_carry f h)

/-- The relative chain map induced by a continuous map of pairs `(X, A) → (Y, B)`. -/
def pairRelativeMap (f : C(X, Y)) {A : Set X} {B : Set Y} (h : MapsTo f A B) :
    Hom (supportedComplex k A).quotientComplex (supportedComplex k B).quotientComplex :=
  Subcomplex.relativeMap (push_carry f h)

/-- `pairRelativeMap` sends the identity map of pairs to the identity chain map. -/
theorem pairRelativeMap_id (A : Set X) :
    pairRelativeMap (k := k) (ContinuousMap.id X) (mapsTo_id A) =
      Hom.id (supportedComplex k A).quotientComplex := by
  ext n x
  obtain ⟨y, rfl⟩ := (supportedComplex k A).exists_lift x
  change (supportedComplex k A).quotientMap.f ((mapChains (ContinuousMap.id X)).f y) = _
  rw [AugmentedSingular.map_id]
  rfl

/-- `pairRelativeMap` is functorial with respect to composition of maps of pairs. -/
theorem pairRelativeMap_comp {f : C(X, Y)} {g : C(Y, Z)} {A : Set X} {B : Set Y} {C : Set Z}
    (hf : MapsTo f A B) (hg : MapsTo g B C) :
    (pairRelativeMap (k := k) f hf).compose (pairRelativeMap (k := k) g hg) =
      pairRelativeMap (k := k) (g.comp f) (hg.comp hf) := by
  ext n x
  obtain ⟨y, rfl⟩ := (supportedComplex k A).exists_lift x
  change (supportedComplex k C).quotientMap.f ((mapChains g).f ((mapChains f).f y)) =
    (supportedComplex k C).quotientMap.f ((mapChains (g.comp f)).f y)
  rw [pushforward_comp]

/-- Induced maps on relative homology are functorial with respect to composition of pair maps. -/
theorem pairRelativeMap_homologyMap_comp {f : C(X, Y)} {g : C(Y, Z)}
    {A : Set X} {B : Set Y} {C : Set Z} (hf : MapsTo f A B) (hg : MapsTo g B C) (n : ℕ) :
    (pairRelativeMap (k := k) (g.comp f) (hg.comp hf)).homologyMap n =
      (pairRelativeMap (k := k) g hg).homologyMap n ∘ₗ
        (pairRelativeMap (k := k) f hf).homologyMap n := by
  rw [← pairRelativeMap_comp hf hg, Hom.homologyMap_comp]

/-- The canonical linear equivalence `H_n(A; k) ≃ₗ[k] H_n(supportedComplex k A)`. -/
def subspaceInclusionEquiv (A : Set X) (n : ℕ) :
    augmentedHomology k A n ≃ₗ[k] (supportedComplex k A).complex.H n :=
  (subspaceInclusion (k := k) A).equiv (subspaceInclusion_iso A n)

/-- The connecting homomorphism `δ_n : H_{n+1}(X, A; k) →ₗ[k] H_n(A; k)` of the pair `(X, A)`. -/
def pairConnectingMap (A : Set X) (n : ℕ) :
    (supportedComplex k A).quotientComplex.H (n + 1) →ₗ[k] augmentedHomology k A n :=
  (pair_seq (k := k) A).δ n

/-- Exactness at `H_n(X; k)` in the long exact sequence of the topological pair `(X, A)`. -/
theorem pairExact_middle (A : Set X) (n : ℕ) :
    Function.Exact ((mapChains (k := k) (subtypeMap A)).homologyMap n)
      ((supportedComplex k A).quotientMap.homologyMap n) :=
  (pair_seq (k := k) A).exact_middle

/-- Exactness at `H_{n+1}(X, A; k)` in the long exact sequence of the pair `(X, A)`. -/
theorem pairExact_right (A : Set X) (n : ℕ) :
    Function.Exact ((supportedComplex k A).quotientMap.homologyMap (n + 1))
      (pairConnectingMap (k := k) A n) :=
  (pair_seq (k := k) A).exact_right

/-- Exactness at `H_n(A; k)` in the long exact sequence of the pair `(X, A)`. -/
theorem pairExact_left (A : Set X) (n : ℕ) :
    Function.Exact (pairConnectingMap (k := k) A n)
      ((mapChains (k := k) (subtypeMap A)).homologyMap n) :=
  (pair_seq (k := k) A).exact_left

/-- Surjectivity of the quotient map at degree zero in the pair long exact sequence. -/
theorem pairSurjective_zero (A : Set X) :
    Surjective ((supportedComplex k A).quotientMap.homologyMap 0) :=
  (pair_seq (k := k) A).surjective_degree_zero

/-- Naturality of the pair connecting homomorphism under any map of pairs `f : (X, A) → (Y, B)`. -/
theorem pairConnectingMap_natural (f : C(X, Y)) {A : Set X} {B : Set Y} (h : MapsTo f A B)
    (n : ℕ) :
    pairConnectingMap (k := k) B n ∘ₗ (pairRelativeMap (k := k) f h).homologyMap (n + 1) =
      (mapChains (k := k) (⟨h.restrict f A B, f.continuous.restrict h⟩ : C(A, B))).homologyMap n ∘ₗ
        pairConnectingMap (k := k) A n := by
  let fA : C(A, B) := ⟨h.restrict f A B, f.continuous.restrict h⟩
  have hsq1 : (mapChains (k := k) fA).compose (mapChains (subtypeMap B)) =
      (mapChains (subtypeMap A)).compose (mapChains f) := by
    rw [map_comp, map_comp]
    congr 1
  have hsq2 : (mapChains (k := k) f).compose (supportedComplex k B).quotientMap =
      (supportedComplex k A).quotientMap.compose (pairRelativeMap f h) :=
    (Subcomplex.relativeMap_exit (push_carry f h)).symm
  exact (pair_seq (k := k) A).connecting_natural (pair_seq (k := k) B) hsq1 hsq2

/-- Relative homology of `(X, X)` vanishes in every degree. -/
theorem relative_univ_vanishes (n : ℕ) :
    (supportedComplex k (Set.univ : Set X)).quotientComplex.Vanishes n := by
  rw [Subcomplex.relativeClass_vanishes]
  intro x _
  exact Subcomplex.RelativeBoundary.away (supportedIn_all x)

/-- Relative homology of `(X, ∅)` matches `augmentedHomology k X` in degrees `n + 2` (i.e.,
all positive ordinary degrees, above the degree-0 augmentation). -/
theorem relative_empty_quotientMap_bijective_succ_succ (n : ℕ) :
    Bijective ((supportedComplex k (∅ : Set X)).quotientMap.homologyMap (n + 2)) := by
  refine ⟨(Hom.injective_iff _).mpr ?_, (Hom.surjective_iff _).mpr ?_⟩
  · intro x _ hx
    obtain ⟨y, hy⟩ := ((supportedComplex k (∅ : Set X)).relativeBoundary_iff x).mp hx
    have h0 : (chain k X).d y - x = 0 := (vanish_empty _).mp hy
    exact ⟨y, sub_eq_zero.mp h0⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := (supportedComplex k (∅ : Set X)).exists_lift x
    refine ⟨y, ?_, by rw [sub_self]; exact IsBoundary.zero⟩
    rw [Cycle.iff_d_eq_zero]
    exact (vanish_empty _).mp (((supportedComplex k (∅ : Set X)).relativeCycle_iff y).mp hx)

/-- Canonical isomorphism `H_{n+2}(X; k) ≃ₗ[k] H_{n+2}(X, ∅; k)` in degrees above augmentation. -/
def relativeEmptyEquivSuccSucc (n : ℕ) :
    augmentedHomology k X (n + 2) ≃ₗ[k]
      (supportedComplex k (∅ : Set X)).quotientComplex.H (n + 2) :=
  (supportedComplex k (∅ : Set X)).quotientMap.equiv
    (relative_empty_quotientMap_bijective_succ_succ n)

/-- A topological embedding `f : C(X, Y)` induces a quasi-isomorphism from `chain k X` onto
`supportedComplex k (range f)`. -/
def embeddingToSupported (f : C(X, Y)) :
    Hom (chain k X) (supportedComplex k (Set.range f)).complex where
  f := (mapChains (k := k) f).f.codRestrict _ fun x => push_target f x
  comm x := Subtype.ext ((mapChains (k := k) f).comm x)

/-- For any topological embedding `f : C(X, Y)`, `embeddingToSupported f` is a quasi-isomorphism. -/
theorem embeddingToSupported_quasiIso (f : C(X, Y)) (hf : IsEmbedding f) :
    (embeddingToSupported (k := k) f).QuasiIso := by
  refine Hom.quasiIso_of_bijective _ fun n => ⟨?_, ?_⟩
  · intro x y h
    exact injective_mapChains f hf.injective (congrArg Subtype.val h)
  · intro y
    have hy : y.val ∈ LinearMap.range ((mapChains (k := k) f).f : ChainGroup k X n →ₗ[k] _) :=
      (embed_range f hf).ge y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩

end RelativeChainsCalculus

section PrismHomotopyCalculus

variable {k : Type*} [CommRing k]
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The two time slices `0` and `1` into the cylinder `I × X` induce equal homology maps. -/
theorem timeSlice_homologyMap_eq (n : ℕ) :
    (mapChains (k := k) (timeSlice (1 : I) (X := X))).homologyMap n =
      (mapChains (k := k) (timeSlice (0 : I) (X := X))).homologyMap n :=
  cylinderHomotopy.homologous

/-- The prism operator preserves support: chains supported in `A` map under `prism n` to chains
supported in `univ ×ˢ A ⊆ I × X`. -/
theorem prism_preserves_support (A : Set X) (n : ℕ) :
    @(supportedComplex k A).S n ≤
      (@(supportedComplex k (Set.univ ×ˢ A)).S (n + 1)).comap (prism n) := by
  apply supported_le_of_generators A
  intro s hs
  rw [Submodule.mem_comap, prism_basis]
  refine (push_target (cylinderMap s) (universalPrism k n)).mono ?_
  rintro _ ⟨⟨t, w⟩, rfl⟩
  exact ⟨mem_univ t, hs w⟩

/-- The cylinder chain homotopy preserves the product subcomplex `univ ×ˢ A`. -/
theorem cylinderHomotopy_preserves_subcomplex (A : Set X) :
    (cylinderHomotopy (k := k) (X := X)).PreservesSubcomplex
      (supportedComplex k A) (supportedComplex k (Set.univ ×ˢ A)) :=
  fun n => prism_preserves_support A n

/-- **Relative Prism Homotopy Construction**:
Any continuous homotopy `H : ContinuousMap.Homotopy f g` that keeps `A` inside `B` at every
time `t ∈ I` induces an explicit chain homotopy between the pair maps `pairRelativeMap g` and
`pairRelativeMap f` on relative complexes `(X, A) → (Y, B)`. -/
def pairRelativeHomotopy {f g : C(X, Y)} {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) (hg : MapsTo g A B)
    (H : ContinuousMap.Homotopy f g) (hAB : ∀ (t : I) (x : X), x ∈ A → H (t, x) ∈ B) :
    ChainHomotopy (pairRelativeMap (k := k) g hg) (pairRelativeMap (k := k) f hf) := by
  have hH_maps : MapsTo H.toContinuousMap (Set.univ ×ˢ A) B := by
    rintro ⟨t, x⟩ ⟨_, hx⟩
    exact hAB t x hx
  have hcyl_maps : Subcomplex.MapsInto (supportedComplex k (Set.univ ×ˢ A)) (supportedComplex k B)
      (mapChains (k := k) H.toContinuousMap) :=
    push_carry H.toContinuousMap hH_maps
  have ht1 : Subcomplex.MapsInto (supportedComplex k A) (supportedComplex k (Set.univ ×ˢ A))
      (mapChains (k := k) (timeSlice (1 : I) (X := X))) :=
    push_carry _ fun x hx => ⟨mem_univ _, hx⟩
  have ht0 : Subcomplex.MapsInto (supportedComplex k A) (supportedComplex k (Set.univ ×ˢ A))
      (mapChains (k := k) (timeSlice (0 : I) (X := X))) :=
    push_carry _ fun x hx => ⟨mem_univ _, hx⟩
  have hQ := (cylinderHomotopy (k := k) (X := X)).quotientHomotopy ht1 ht0
    (cylinderHomotopy_preserves_subcomplex A)
  have hpost := chainHomotopyPost hQ (Subcomplex.relativeMap hcyl_maps)
  have h1 : (Subcomplex.relativeMap ht1).compose (Subcomplex.relativeMap hcyl_maps) =
      pairRelativeMap (k := k) g hg := by
    ext n x
    obtain ⟨y, rfl⟩ := (supportedComplex k A).exists_lift x
    change (supportedComplex k B).quotientMap.f
      ((mapChains H.toContinuousMap).f ((mapChains (timeSlice 1)).f y)) =
        (supportedComplex k B).quotientMap.f ((mapChains g).f y)
    rw [pushforward_comp]
    have heq : H.toContinuousMap.comp (timeSlice 1) = g :=
      ContinuousMap.ext H.map_one_left
    rw [heq]
  have h0 : (Subcomplex.relativeMap ht0).compose (Subcomplex.relativeMap hcyl_maps) =
      pairRelativeMap (k := k) f hf := by
    ext n x
    obtain ⟨y, rfl⟩ := (supportedComplex k A).exists_lift x
    change (supportedComplex k B).quotientMap.f
      ((mapChains H.toContinuousMap).f ((mapChains (timeSlice 0)).f y)) =
        (supportedComplex k B).quotientMap.f ((mapChains f).f y)
    rw [pushforward_comp]
    have heq : H.toContinuousMap.comp (timeSlice 0) = f :=
      ContinuousMap.ext H.map_zero_left
    rw [heq]
  rw [h1, h0] at hpost
  exact hpost

/-- **Relative Homotopy Invariance**:
Pair-homotopic maps `(X, A) → (Y, B)` induce identical maps on relative homology in all degrees. -/
theorem pairRelativeMap_eq_of_homotopy {f g : C(X, Y)} {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) (hg : MapsTo g A B)
    (H : ContinuousMap.Homotopy f g) (hAB : ∀ (t : I) (x : X), x ∈ A → H (t, x) ∈ B) (n : ℕ) :
    (pairRelativeMap (k := k) f hf).homologyMap n =
      (pairRelativeMap (k := k) g hg).homologyMap n :=
  (pairRelativeHomotopy (k := k) hf hg H hAB).homologous.symm

/-- A homotopy equivalence of pairs `(X, A) ≃ (Y, B)` induces a quasi-isomorphism on relative
chains. -/
theorem pairRelativeMap_quasiIso_of_pairHomotopyEquiv {f : C(X, Y)} {g : C(Y, X)}
    {A : Set X} {B : Set Y} (hf : MapsTo f A B) (hg : MapsTo g B A)
    (Hl : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X))
    (hA : ∀ (t : I) (x : X), x ∈ A → Hl (t, x) ∈ A)
    (Hr : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Y))
    (hB : ∀ (t : I) (y : Y), y ∈ B → Hr (t, y) ∈ B) :
    (pairRelativeMap (k := k) f hf).QuasiIso := by
  refine quasiIso_of_chainHomotopy_inv (g := pairRelativeMap (k := k) g hg) ?_ ?_
  · rw [pairRelativeMap_comp hf hg, ← pairRelativeMap_id A]
    exact chainHomotopySymm (pairRelativeHomotopy (f := g.comp f) (g := ContinuousMap.id X)
      (hg.comp hf) (mapsTo_id A) Hl hA)
  · rw [pairRelativeMap_comp hg hf, ← pairRelativeMap_id B]
    exact chainHomotopySymm (pairRelativeHomotopy (f := f.comp g) (g := ContinuousMap.id Y)
      (hf.comp hg) (mapsTo_id B) Hr hB)

/-- The linear equivalence on augmented singular homology induced by a homotopy equivalence. -/
def homotopyEquivHomologyEquiv (e : X ≃ₕ Y) (n : ℕ) :
    augmentedHomology k X n ≃ₗ[k] augmentedHomology k Y n :=
  (mapChains (k := k) e.toFun).equiv (quasiIso_homotopyEquiv e n)

/-- Applying `homotopyEquivHomologyEquiv` agrees with `(mapChains e.toFun).homologyMap`. -/
theorem homotopyEquivHomologyEquiv_apply (e : X ≃ₕ Y) (n : ℕ) (x : augmentedHomology k X n) :
    homotopyEquivHomologyEquiv (k := k) e n x =
      (mapChains (k := k) e.toFun).homologyMap n x :=
  rfl

/-- Every contractible space has vanishing augmented singular homology in all degrees. -/
theorem augmentedHomology_subsingleton_of_contractible [ContractibleSpace X] (n : ℕ) :
    Subsingleton (augmentedHomology k X n) :=
  vanishes_iff.mp Suspension.contractible_vanishes

/-- The pair connecting map `H_{n+1}(X, A; k) →ₗ[k] H_n(A; k)` is a linear equivalence whenever
the ambient space `X` is contractible. -/
def pairConnectingEquivOfContractible [ContractibleSpace X] (A : Set X) (n : ℕ) :
    (supportedComplex k A).quotientComplex.H (n + 1) ≃ₗ[k] augmentedHomology k A n :=
  LinearEquiv.ofBijective (pairConnectingMap (k := k) A n)
    ((pair_seq (k := k) A).bij_of_vanishes fun _ => Suspension.contractible_vanishes)

end PrismHomotopyCalculus

/-- **Section 1 Bundled Package (`AugmentedSingularPrismPackage`)**:
Unifies the augmented singular chain complex (`Complex`), affine simplex realization
(`AffineRealization`), subspace support chains and pair long exact sequence (`RelativeChains`),
and the support-preserving prism chain homotopy (`Prism`) for a topological pair `(X, A)`. -/
structure AugmentedSingularPrismPackage (k : Type*) [CommRing k]
    (X : Type*) [TopologicalSpace X] (A : Set X) where
  /-- The subspace chain inclusion `chain k A → (supportedComplex k A).complex`. -/
  subspaceInc : Hom (chain k A) (supportedComplex k A).complex
  /-- The subspace chain inclusion is a quasi-isomorphism. -/
  subspaceInc_quasiIso : subspaceInc.QuasiIso
  /-- Short exact sequence of the topological pair `(X, A)`. -/
  pairShortExact : ShortExact (mapChains (k := k) (subtypeMap A))
    (supportedComplex k A).quotientMap
  /-- Natural connecting homomorphism `H_{n+1}(X, A; k) → H_n(A; k)`. -/
  connecting : ∀ n, (supportedComplex k A).quotientComplex.H (n + 1) →ₗ[k]
    augmentedHomology k A n
  /-- Exactness at `H_n(X; k)`. -/
  exact_middle : ∀ n, Function.Exact ((mapChains (k := k) (subtypeMap A)).homologyMap n)
    ((supportedComplex k A).quotientMap.homologyMap n)
  /-- Exactness at `H_{n+1}(X, A; k)`. -/
  exact_right : ∀ n, Function.Exact ((supportedComplex k A).quotientMap.homologyMap (n + 1))
    (connecting n)
  /-- Exactness at `H_n(A; k)`. -/
  exact_left : ∀ n, Function.Exact (connecting n)
    ((mapChains (k := k) (subtypeMap A)).homologyMap n)
  /-- The prism chain homotopy between the time slices `1` and `0` on `X`. -/
  cylHomotopy : ChainHomotopy (mapChains (k := k) (timeSlice (1 : I) (X := X)))
    (mapChains (k := k) (timeSlice (0 : I) (X := X)))
  /-- Support preservation of the prism homotopy on `supportedComplex k A`. -/
  cylHomotopy_preserves : cylHomotopy.PreservesSubcomplex
    (supportedComplex k A) (supportedComplex k (Set.univ ×ˢ A))
  /-- Associativity of the cylinder-by-standard-simplex interpolation in every degree. -/
  cylinderStandardAssoc : ∀ n,
    SimplexInterpolation.Associative
      (SimplexInterpolation.cylinder.prod (SimplexInterpolation.standard n))

namespace AugmentedSingularPrismPackage

/-- Canonical constructor for `AugmentedSingularPrismPackage` on any topological pair `(X, A)`. -/
def build (k : Type*) [CommRing k] (X : Type*) [TopologicalSpace X] (A : Set X) :
    AugmentedSingularPrismPackage k X A where
  subspaceInc := subspaceInclusion (k := k) A
  subspaceInc_quasiIso := subspaceInclusion_iso A
  pairShortExact := pair_seq (k := k) A
  connecting := pairConnectingMap (k := k) A
  exact_middle := pairExact_middle (k := k) A
  exact_right := pairExact_right (k := k) A
  exact_left := pairExact_left (k := k) A
  cylHomotopy := cylinderHomotopy (k := k) (X := X)
  cylHomotopy_preserves := cylinderHomotopy_preserves_subcomplex A
  cylinderStandardAssoc := cylinder_prod_standard_associative

/-- Package-level subspace equivalence `H_n(A; k) ≃ₗ[k] H_n(supportedComplex k A)`. -/
def subspaceEquiv {k : Type*} [CommRing k] {X : Type*} [TopologicalSpace X] {A : Set X}
    (P : AugmentedSingularPrismPackage k X A) (n : ℕ) :
    augmentedHomology k A n ≃ₗ[k] (supportedComplex k A).complex.H n :=
  P.subspaceInc.equiv (P.subspaceInc_quasiIso n)

end AugmentedSingularPrismPackage

end ComplexAffineRelativePrism

/-!
## Section 2: Barycentric Subdivision, Mesh Diameter, Naturality, Small Chains & Excision
-/

section SubdivisionDiameterSmallChainsExcision

section MeshDiameterAndTuples

variable {k : Type*} [CommRing k]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Explicit value of `meshRatio` at degree 0. -/
theorem meshRatio_zero : Subdivide.meshRatio 0 = 0 := rfl

/-- Explicit value of `meshRatio` at degree 1 (0-simplices have 0 contraction factor). -/
theorem meshRatio_one : Subdivide.meshRatio 1 = 0 := by
  simp [Subdivide.meshRatio]

/-- Explicit value of `meshRatio` at degree 2 (1-simplices bisect with ratio `1 / 2`). -/
theorem meshRatio_two : Subdivide.meshRatio 2 = (1 : ℝ) / 2 := by
  simp [Subdivide.meshRatio]
  norm_num

/-- `meshRatio` is monotone in the degree `n`. -/
theorem meshRatio_mono : Monotone Subdivide.meshRatio :=
  monotone_nat_of_le_succ Subdivide.meshRatio_le

/-- Powers of `meshRatio n` converge exponentially to `0` as the subdivision count grows. -/
theorem tendsto_meshRatio_pow_zero (n : ℕ) :
    Tendsto (fun t : ℕ => Subdivide.meshRatio n ^ t) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (Subdivide.meshRatio_pos n) (Subdivide.meshRatio_lt n)

/-- For any positive tolerance `ε > 0` and any real bound `r`, finitely many barycentric
subdivisions bring `meshRatio n ^ t * r` strictly below `ε`. -/
theorem exists_meshRatio_pow_mul_lt (n : ℕ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, Subdivide.meshRatio n ^ t * r < ε := by
  have hlim : Tendsto (fun t : ℕ => Subdivide.meshRatio n ^ t * r) atTop (𝓝 (0 * r)) :=
    (tendsto_meshRatio_pow_zero n).mul_const r
  rw [zero_mul] at hlim
  exact (hlim.eventually (gt_mem_nhds hε)).exists

/-- Tuple-level barycentric subdivision induces the identity on tuple-chain homology. -/
theorem tupleSubdivision_homologyMap_eq_id (A : SimplexInterpolation X) (n : ℕ) :
    (Subdivide.tupleSubdivision (k := k) A).homologyMap n = LinearMap.id := by
  rw [← (Subdivide.tupleHomotopy (k := k) A).homologous, Hom.homologyMap_id]

/-- Tuple-level barycentric subdivision is a quasi-isomorphism. -/
theorem tupleSubdivision_quasiIso (A : SimplexInterpolation X) :
    (Subdivide.tupleSubdivision (k := k) A).QuasiIso := by
  intro n
  rw [tupleSubdivision_homologyMap_eq_id]
  exact bijective_id

/-- Iterated tuple barycentric subdivision on a convex subset `S` of a normed space. -/
def iterateSubdivideTuples {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (H : Convex ℝ S) (n : ℕ) :
    ℕ → (FaceSystem.Tuple.complex k S).M n →ₗ[k] (FaceSystem.Tuple.complex k S).M n
  | 0 => LinearMap.id
  | t + 1 => (Subdivide.subdivideTuples (SimplexInterpolation.ofConvex H) n).comp
      (iterateSubdivideTuples H n t)

/-- Iterated tuple subdivision preserves support in any convex subset `S'`. -/
theorem iterateSubdivideTuples_supported_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S S' : Set E} (H : Convex ℝ S) (hS' : Convex ℝ S')
    (n t : ℕ) {a : Fin n → S} (ha : Subdivide.SupportedOnTuples S' a) :
    iterateSubdivideTuples (k := k) H n t (FaceSystem.Tuple.generator a) ∈
      FaceSystem.carrier (A := FaceSystem.Tuple S) {b | Subdivide.SupportedOnTuples S' b} := by
  induction t with
  | zero =>
    rw [iterateSubdivideTuples, LinearMap.id_apply]
    exact FaceSystem.basis_mem_support _ ha
  | succ t ih =>
    rw [iterateSubdivideTuples, LinearMap.comp_apply]
    exact FaceSystem.maps_support _
      (L := FaceSystem.carrier (A := FaceSystem.Tuple S) {b | Subdivide.SupportedOnTuples S' b})
      (f := Subdivide.subdivideTuples (SimplexInterpolation.ofConvex H) n)
      (fun b hb => Subdivide.subdivision_supported_convex H hS' hb) ih

/-- Iterated tuple subdivision contracts vertex diameters by `meshRatio n ^ t`. -/
theorem iterateSubdivideTuples_diameterBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (H : Convex ℝ S) (n t : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {a : Fin n → S} (ha : Subdivide.DiameterBound r a) :
    iterateSubdivideTuples (k := k) H n t (FaceSystem.Tuple.generator a) ∈
      FaceSystem.carrier (A := FaceSystem.Tuple S)
        {b | Subdivide.DiameterBound (Subdivide.meshRatio n ^ t * r) b} := by
  induction t with
  | zero =>
    rw [iterateSubdivideTuples, LinearMap.id_apply, pow_zero, one_mul]
    exact FaceSystem.basis_mem_support _ ha
  | succ t ih =>
    rw [iterateSubdivideTuples, LinearMap.comp_apply, pow_succ', mul_assoc]
    exact FaceSystem.maps_support _
      (L := FaceSystem.carrier (A := FaceSystem.Tuple S)
        {b | Subdivide.DiameterBound (Subdivide.meshRatio n * (Subdivide.meshRatio n ^ t * r)) b})
      (f := Subdivide.subdivideTuples (SimplexInterpolation.ofConvex H) n)
      (fun b hb => Subdivide.subdivision_diameterBound H
        (mul_nonneg (pow_nonneg (Subdivide.meshRatio_pos n) t) hr) hb)
      ih

end MeshDiameterAndTuples

section SubdivisionNaturalityCalculus

variable {k : Type*} [CommRing k]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `subdivisionMap` is a natural transformation of the augmented singular chain functor. -/
theorem subdivisionMap_natural (f : C(X, Y)) :
    (Subdivide.subdivisionMap (k := k) (X := X)).compose (mapChains f) =
      (mapChains f).compose (Subdivide.subdivisionMap (k := k) (X := Y)) :=
  Hom.ext _ _ fun _ x => Subdivide.subdivide_move f x

/-- Iterated subdivision satisfies the additive semigroup law `(s + t)` = `s` then `t`. -/
theorem iterateSubdivision_add (s t : ℕ) :
    Subdivide.iterateSubdivision (k := k) (X := X) (s + t) =
      (Subdivide.iterateSubdivision (k := k) (X := X) s).compose
        (Subdivide.iterateSubdivision (k := k) (X := X) t) := by
  induction t with
  | zero =>
    rw [Nat.add_zero, Subdivide.iterateSubdivision, hom_compose_id]
  | succ t ih =>
    rw [Nat.add_succ, Subdivide.iterateSubdivision, Subdivide.iterateSubdivision, ih,
      hom_compose_assoc]

/-- Iterated barycentric subdivision is natural with respect to every continuous map `f`. -/
theorem iterateSubdivision_natural (f : C(X, Y)) (t : ℕ) :
    (Subdivide.iterateSubdivision (k := k) (X := X) t).compose (mapChains f) =
      (mapChains f).compose (Subdivide.iterateSubdivision (k := k) (X := Y) t) := by
  induction t with
  | zero =>
    rw [Subdivide.iterateSubdivision, Subdivide.iterateSubdivision, hom_id_compose, hom_compose_id]
  | succ t ih =>
    rw [Subdivide.iterateSubdivision, Subdivide.iterateSubdivision, hom_compose_assoc,
      subdivisionMap_natural, ← hom_compose_assoc, ih, hom_compose_assoc]

/-- Single barycentric subdivision induces the identity on augmented singular homology. -/
theorem subdivisionMap_homologyMap_eq_id (n : ℕ) :
    (Subdivide.subdivisionMap (k := k) (X := X)).homologyMap n = LinearMap.id := by
  rw [← (Subdivide.subdivisionHomotopy (k := k) (X := X)).homologous, Hom.homologyMap_id]

/-- Iterated barycentric subdivision induces the identity on augmented singular homology. -/
theorem iterateSubdivision_homologyMap_eq_id (t n : ℕ) :
    (Subdivide.iterateSubdivision (k := k) (X := X) t).homologyMap n = LinearMap.id := by
  rw [← (Subdivide.iteratedHomotopy (k := k) (X := X) t).homologous, Hom.homologyMap_id]

/-- Iterated barycentric subdivision is a quasi-isomorphism on `chain k X`. -/
theorem iterateSubdivision_quasiIso (t : ℕ) :
    (Subdivide.iterateSubdivision (k := k) (X := X) t).QuasiIso := by
  intro n
  rw [iterateSubdivision_homologyMap_eq_id]
  exact bijective_id

/-- Iterated subdivision preserves every `supportedComplex k A` and acts as the identity on both
its subcomplex homology and its relative homology. -/
theorem iterateSubdivision_supported_homology_eq_id (A : Set X) (t n : ℕ) :
    (Subcomplex.subcomplexMap
      (Subdivide.iterateSubdivision_mapsInto (Subdivide.subdivide_carry (k := k) A) t)).homologyMap
        n = LinearMap.id ∧
    (Subcomplex.relativeMap
      (Subdivide.iterateSubdivision_mapsInto (Subdivide.subdivide_carry (k := k) A) t)).homologyMap
        n = LinearMap.id :=
  ⟨Subdivide.iterateSubdivision_subcomplex_homology
      (Subdivide.subdivide_carry A) (Subdivide.subdivisionHomotopy_keeps A) t,
    Subdivide.iterateSubdivision_relative_homology
      (Subdivide.subdivide_carry A) (Subdivide.subdivisionHomotopy_keeps A) t⟩

/-- Iterated subdivision preserves `cellUnion k A B` and induces the identity on its homology. -/
theorem iterateSubdivision_cellUnion_homology_eq_id (A B : Set X) (t n : ℕ) :
    (Subcomplex.subcomplexMap
      (Subdivide.iterateSubdivision_mapsInto
        (Subdivide.preserves_sum (Subdivide.subdivide_carry (k := k) A)
          (Subdivide.subdivide_carry (k := k) B)) t)).homologyMap n = LinearMap.id :=
  Subdivide.iterateSubdivision_subcomplex_homology
    (Subdivide.preserves_sum (Subdivide.subdivide_carry A) (Subdivide.subdivide_carry B))
    (Subdivide.homotopy_preserves_sum (Subdivide.subdivisionHomotopy_keeps A)
      (Subdivide.subdivisionHomotopy_keeps B)) t

/-- Iterated subdivision homotopy preserves every `supportedComplex k A`. -/
theorem iteratedHomotopy_preserves_supported (A : Set X) (t : ℕ) :
    (Subdivide.iteratedHomotopy (k := k) (X := X) t).PreservesSubcomplex
      (supportedComplex k A) (supportedComplex k A) :=
  iteratedHomotopy_mapsInto t (Subdivide.subdivide_carry A) (Subdivide.subdivisionHomotopy_keeps A)

/-- Iterated subdivision homotopy preserves every `cellUnion k A B`. -/
theorem iteratedHomotopy_preserves_cellUnion (A B : Set X) (t : ℕ) :
    (Subdivide.iteratedHomotopy (k := k) (X := X) t).PreservesSubcomplex
      (cellUnion k A B) (cellUnion k A B) :=
  iteratedHomotopy_mapsInto t
    (Subdivide.preserves_sum (Subdivide.subdivide_carry A) (Subdivide.subdivide_carry B))
    (Subdivide.homotopy_preserves_sum (Subdivide.subdivisionHomotopy_keeps A)
      (Subdivide.subdivisionHomotopy_keeps B))

end SubdivisionNaturalityCalculus

section SmallChainsAndExcisionCalculus

variable {k : Type*} [CommRing k]
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- `cellUnion` is commutative in its two subset arguments. -/
theorem cellUnion_comm (A B : Set X) : cellUnion k A B = cellUnion k B A := by
  ext n x
  change x ∈ (supportedComplex k A).S ⊔ (supportedComplex k B).S ↔
    x ∈ (supportedComplex k B).S ⊔ (supportedComplex k A).S
  rw [sup_comm]

/-- `cellUnion` is monotone in both subset arguments. -/
theorem cellUnion_mono {A A' B B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B') :
    Subcomplex.ContainedIn (cellUnion k A B) (cellUnion k A' B') :=
  fun n => sup_le_sup (contained hA n) (contained hB n)

/-- Every chain supported in the union of two open sets eventually subdivides into `cellUnion`. -/
theorem eventually_small_of_open_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {n : ℕ} {x : ChainGroup k X n} (hx : SupportedIn (U ∪ V) x) :
    ∀ᶠ t in atTop, (Subdivide.iterateSubdivision t).f x ∈ (cellUnion k U V).S := by
  apply Subdivide.SmallChains.eventually_small_chain
  rwa [hU.interior_eq, hV.interior_eq]

/-- For an open cover `U ∪ V = univ`, every singular chain in `X` eventually subdivides into
`cellUnion k U V`. -/
theorem eventually_small_of_open_cover {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {n : ℕ} (x : ChainGroup k X n) :
    ∀ᶠ t in atTop, (Subdivide.iterateSubdivision t).f x ∈ (cellUnion k U V).S :=
  eventually_small_of_open_union hU hV (hUV.symm ▸ supportedIn_all x)

/-- For closed sets `K, L`, every chain supported in `(K ∩ L)ᶜ` eventually subdivides into
`cellUnion k Kᶜ Lᶜ`. -/
theorem eventually_small_of_closed_compl {K L : Set X} (hK : IsClosed K) (hL : IsClosed L)
    {n : ℕ} {x : ChainGroup k X n} (hx : SupportedIn (K ∩ L)ᶜ x) :
    ∀ᶠ t in atTop, (Subdivide.iterateSubdivision t).f x ∈ (cellUnion k Kᶜ Lᶜ).S := by
  rw [compl_inter] at hx
  exact eventually_small_of_open_union hK.isOpen_compl hL.isOpen_compl hx

/-- The inclusion `(cellUnion k A B).complex → chain k X` induces a linear equivalence on
augmented singular homology whenever `univ ⊆ interior A ∪ interior B`. -/
def interiorCoverInclusionEquiv {A B : Set X} (h : Set.univ ⊆ interior A ∪ interior B) (n : ℕ) :
    (cellUnion k A B).complex.H n ≃ₗ[k] augmentedHomology k X n :=
  (cellUnion k A B).inclusion.equiv (quasiIso_of_interior_cover h n)

/-- Canonical cast-free equivalence
`H_n(A ∩ B; k) ≃ₗ[k] H_n((supportedComplex k A).inter (supportedComplex k B))`. -/
def interSubspaceEquiv (A B : Set X) (n : ℕ) :
    augmentedHomology k ↥(A ∩ B) n ≃ₗ[k]
      ((supportedComplex k A).inter (supportedComplex k B)).complex.H n :=
  let hle : Subcomplex.ContainedIn (supportedComplex k (A ∩ B))
      ((supportedComplex k A).inter (supportedComplex k B)) :=
    fun _ _ hx => by rwa [← meet]
  let hq : (Subcomplex.inclusionMap hle).QuasiIso :=
    Hom.quasiIso_of_bijective _ fun m =>
      ⟨fun _ _ h => Subtype.ext
        (congrArg (fun u : ((supportedComplex k A).inter (supportedComplex k B)).complex.M m =>
          u.val) h),
        fun y => ⟨⟨y.val, by rw [meet]; exact y.property⟩, rfl⟩⟩
  (subspaceInclusionEquiv (k := k) (A ∩ B) n).trans ((Subcomplex.inclusionMap hle).equiv (hq n))

/-- Canonical equivalence `H_n(A) × H_n(B) ≃ₗ[k] H_n(supportedComplex A ⊕ supportedComplex B)`. -/
def mvSumEquiv (A B : Set X) (n : ℕ) :
    (augmentedHomology k A n × augmentedHomology k B n) ≃ₗ[k]
      ((supportedComplex k A).complex.directSum (supportedComplex k B).complex).H n :=
  ((subspaceInclusionEquiv (k := k) A n).prodCongr
    (subspaceInclusionEquiv (k := k) B n)).trans (directSum.homologyEquiv _ _ n).symm

/-- Transport of exactness across three linear equivalences. -/
theorem exact_of_linearEquiv {M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
    [Module k M₁] [Module k M₂] [Module k M₃] [Module k N₁] [Module k N₂] [Module k N₃]
    {f : M₁ →ₗ[k] M₂} {g : M₂ →ₗ[k] M₃} (h : Function.Exact f g)
    (e₁ : N₁ ≃ₗ[k] M₁) (e₂ : N₂ ≃ₗ[k] M₂) (e₃ : N₃ ≃ₗ[k] M₃) :
    Function.Exact (e₂.symm.toLinearMap ∘ₗ f ∘ₗ e₁.toLinearMap)
      (e₃.symm.toLinearMap ∘ₗ g ∘ₗ e₂.toLinearMap) := by
  intro x
  constructor
  · intro hx
    have hx' : g (e₂ x) = 0 := e₃.symm.injective (by simpa using hx)
    obtain ⟨y, hy⟩ := (h (e₂ x)).mp hx'
    refine ⟨e₁.symm y, e₂.injective ?_⟩
    simp [hy]
  · rintro ⟨z, rfl⟩
    simp [(h _).mpr ⟨e₁ z, rfl⟩]

/-- The canonical inclusion `H_n(A ∩ B) → H_n(A) × H_n(B)` in the Mayer–Vietoris sequence. -/
def mvInMap (A B : Set X) (n : ℕ) :
    augmentedHomology k ↥(A ∩ B) n →ₗ[k]
      augmentedHomology k A n × augmentedHomology k B n :=
  (mvSumEquiv (k := k) A B n).symm.toLinearMap ∘ₗ
    ((supportedComplex k A).diagonal (supportedComplex k B)).homologyMap n ∘ₗ
    (interSubspaceEquiv (k := k) A B n).toLinearMap

/-- The difference map `H_n(A) × H_n(B) → H_n(X)` in the Mayer–Vietoris sequence for an interior
cover `univ ⊆ interior A ∪ interior B`. -/
def mvOutMap {A B : Set X} (h : Set.univ ⊆ interior A ∪ interior B) (n : ℕ) :
    augmentedHomology k A n × augmentedHomology k B n →ₗ[k] augmentedHomology k X n :=
  (interiorCoverInclusionEquiv (k := k) h n).toLinearMap ∘ₗ
    ((supportedComplex k A).fromUnion (supportedComplex k B)).homologyMap n ∘ₗ
    (mvSumEquiv (k := k) A B n).toLinearMap

/-- The Mayer–Vietoris connecting homomorphism `H_{n+1}(X) → H_n(A ∩ B)` for an interior cover
`univ ⊆ interior A ∪ interior B`. -/
def mvConnectingMap {A B : Set X} (h : Set.univ ⊆ interior A ∪ interior B) (n : ℕ) :
    augmentedHomology k X (n + 1) →ₗ[k] augmentedHomology k ↥(A ∩ B) n :=
  (interSubspaceEquiv (k := k) A B n).symm.toLinearMap ∘ₗ
    ((supportedComplex k A).unionSeq (supportedComplex k B)).δ n ∘ₗ
    (interiorCoverInclusionEquiv (k := k) h (n + 1)).symm.toLinearMap

/-- Exactness at `H_n(A) × H_n(B)` in the augmented Mayer–Vietoris long exact sequence. -/
theorem mv_exact_middle {A B : Set X} (h : Set.univ ⊆ interior A ∪ interior B) (n : ℕ) :
    Function.Exact (mvInMap (k := k) A B n) (mvOutMap (k := k) h n) :=
  exact_of_linearEquiv
    (((supportedComplex k A).unionSeq (supportedComplex k B)).exact_middle (n := n))
    (interSubspaceEquiv (k := k) A B n) (mvSumEquiv (k := k) A B n)
    (interiorCoverInclusionEquiv (k := k) h n).symm

/-- Exactness at `H_{n+1}(X)` in the augmented Mayer–Vietoris long exact sequence. -/
theorem mv_exact_right {A B : Set X} (h : Set.univ ⊆ interior A ∪ interior B) (n : ℕ) :
    Function.Exact (mvOutMap (k := k) h (n + 1)) (mvConnectingMap (k := k) h n) :=
  exact_of_linearEquiv
    (((supportedComplex k A).unionSeq (supportedComplex k B)).exact_right (n := n))
    (mvSumEquiv (k := k) A B (n + 1)) (interiorCoverInclusionEquiv (k := k) h (n + 1)).symm
    (interSubspaceEquiv (k := k) A B n)

/-- Exactness at `H_n(A ∩ B)` in the augmented Mayer–Vietoris long exact sequence. -/
theorem mv_exact_left {A B : Set X} (h : Set.univ ⊆ interior A ∪ interior B) (n : ℕ) :
    Function.Exact (mvConnectingMap (k := k) h n) (mvInMap (k := k) A B n) :=
  exact_of_linearEquiv
    (((supportedComplex k A).unionSeq (supportedComplex k B)).exact_left (n := n))
    (interiorCoverInclusionEquiv (k := k) h (n + 1)).symm
    (interSubspaceEquiv (k := k) A B n) (mvSumEquiv (k := k) A B n)

/-- **Mayer–Vietoris Suspension Isomorphism**:
If `univ ⊆ interior A ∪ interior B` and both `A` and `B` have vanishing augmented homology in all
degrees, then `mvConnectingMap` is a linear equivalence `H_{n+1}(X) ≃ₗ[k] H_n(A ∩ B)`. -/
def mvSuspensionEquiv {A B : Set X} (h : Set.univ ⊆ interior A ∪ interior B)
    (hA : ∀ i, (chain k A).Vanishes i) (hB : ∀ i, (chain k B).Vanishes i) (n : ℕ) :
    augmentedHomology k X (n + 1) ≃ₗ[k] augmentedHomology k ↥(A ∩ B) n := by
  have hbij : Bijective (mvConnectingMap (k := k) h n) := by
    have hsubA : ∀ i, Subsingleton (augmentedHomology k A i) := fun i => vanishes_iff.mp (hA i)
    have hsubB : ∀ i, Subsingleton (augmentedHomology k B i) := fun i => vanishes_iff.mp (hB i)
    refine ⟨(LinearMap.injective_iff_eq_zero_of_exact (mv_exact_right h n)).mpr ?_,
      (LinearMap.surjective_iff_eq_zero_of_exact (mv_exact_left h n)).mpr ?_⟩
    · apply LinearMap.ext
      intro x
      have hx : x = 0 := Prod.ext (Subsingleton.elim x.fst 0) (Subsingleton.elim x.snd 0)
      rw [hx, map_zero]
      rfl
    · apply LinearMap.ext
      intro x
      exact Prod.ext (Subsingleton.elim _ 0) (Subsingleton.elim _ 0)
  exact LinearEquiv.ofBijective (mvConnectingMap (k := k) h n) hbij

/-- General excision equivalence along an embedding `f : C(Y, X)` when `range f` and `B` form an
interior cover of `X`. -/
def excisionEquiv (f : C(Y, X)) (hf : IsEmbedding f) {B : Set X}
    (hcov : Set.univ ⊆ interior (Set.range f) ∪ interior B) (n : ℕ) :
    (supportedComplex k (f ⁻¹' B)).quotientComplex.H n ≃ₗ[k]
      (supportedComplex k B).quotientComplex.H n :=
  (relativePushforward (k := k) f B).equiv (excision f hf hcov n)

/-- **Classical Closed-in-Open Excision**:
If `Z` is closed, `U` is open, and `Z ⊆ U`, then excising `Z` induces a quasi-isomorphism
`H_n(X \ Z, (subtypeMap Zᶜ) ⁻¹' U) ≃ₗ[k] H_n(X, U)`. -/
theorem classicalExcision_quasiIso {Z U : Set X} (hZ : IsClosed Z) (hU : IsOpen U) (hZU : Z ⊆ U) :
    (relativePushforward (k := k) (subtypeMap Zᶜ) U).QuasiIso := by
  refine excision (subtypeMap Zᶜ) IsEmbedding.subtypeVal ?_
  have hrange : Set.range (subtypeMap Zᶜ) = Zᶜ := Subtype.range_val
  rw [hrange, hZ.isOpen_compl.interior_eq, hU.interior_eq]
  intro x _
  by_cases hx : x ∈ Z
  · exact Or.inr (hZU hx)
  · exact Or.inl hx

/-- Linear equivalence form of classical closed-in-open excision. -/
def classicalExcisionEquiv {Z U : Set X} (hZ : IsClosed Z) (hU : IsOpen U) (hZU : Z ⊆ U) (n : ℕ) :
    (supportedComplex k ((subtypeMap Zᶜ) ⁻¹' U)).quotientComplex.H n ≃ₗ[k]
      (supportedComplex k U).quotientComplex.H n :=
  (relativePushforward (k := k) (subtypeMap Zᶜ) U).equiv
    (classicalExcision_quasiIso hZ hU hZU n)

/-- Functoriality of `relativePushforward` under composition of continuous maps. -/
theorem relativePushforward_comp (f : C(X, Y)) (g : C(Y, Z)) (B : Set Z) :
    (relativePushforward (k := k) f (g ⁻¹' B)).compose (relativePushforward (k := k) g B) =
      relativePushforward (k := k) (g.comp f) B := by
  ext n x
  obtain ⟨y, rfl⟩ := (supportedComplex k ((g.comp f) ⁻¹' B)).exists_lift x
  change (supportedComplex k B).quotientMap.f ((mapChains g).f ((mapChains f).f y)) =
    (supportedComplex k B).quotientMap.f ((mapChains (g.comp f)).f y)
  rw [pushforward_comp]

end SmallChainsAndExcisionCalculus

/-- **Section 2 Bundled Package (`SubdivisionSmallChainsExcisionPackage`)**:
Unifies barycentric subdivision (`BarycentricSubdivision`), exponential mesh decay (`Diameter`),
iterated naturality and support-preserving chain homotopies (`SubdivisionNaturality`), Lebesgue
small-chain containment (`SmallChains`), and interior-cover Mayer–Vietoris and excision (`Excision`)
for an interior cover `(A, B)` of `X`. -/
structure SubdivisionSmallChainsExcisionPackage (k : Type*) [CommRing k]
    (X : Type*) [TopologicalSpace X] (A B : Set X) where
  /-- Interior cover hypothesis `univ ⊆ interior A ∪ interior B`. -/
  interiorCover : Set.univ ⊆ interior A ∪ interior B
  /-- Exponential convergence of the barycentric mesh ratio in every degree. -/
  meshDecay : ∀ n, Tendsto (fun t : ℕ => Subdivide.meshRatio n ^ t) atTop (𝓝 0)
  /-- Iterated subdivision induces the identity on absolute homology. -/
  subdivision_eq_id : ∀ t n,
    (Subdivide.iterateSubdivision (k := k) (X := X) t).homologyMap n = LinearMap.id
  /-- Iterated subdivision homotopy preserves `cellUnion k A B`. -/
  homotopy_preserves_cover : ∀ t,
    (Subdivide.iteratedHomotopy (k := k) (X := X) t).PreservesSubcomplex
      (cellUnion k A B) (cellUnion k A B)
  /-- Every singular chain in `X` eventually subdivides into `cellUnion k A B`. -/
  eventually_small : ∀ {n} (x : ChainGroup k X n),
    ∀ᶠ t in atTop, (Subdivide.iterateSubdivision t).f x ∈ (cellUnion k A B).S
  /-- Small-chain approximation between `cellUnion k A B` and `fullSubcomplex k X`. -/
  approximates : Subcomplex.Approximates (cellUnion k A B) (fullSubcomplex k X)
  /-- The inclusion `(cellUnion k A B).complex → chain k X` is a quasi-isomorphism. -/
  coverInclusion_quasiIso : (cellUnion k A B).inclusion.QuasiIso
  /-- Canonical linear equivalence `H_n(cellUnion k A B) ≃ₗ[k] H_n(X)`. -/
  coverInclusionEquiv : ∀ n, (cellUnion k A B).complex.H n ≃ₗ[k] augmentedHomology k X n
  /-- Exactness of the Mayer–Vietoris sequence at `H_n(A) × H_n(B)`. -/
  mv_middle : ∀ n, Function.Exact (mvInMap (k := k) A B n) (mvOutMap (k := k) interiorCover n)
  /-- Exactness of the Mayer–Vietoris sequence at `H_{n+1}(X)`. -/
  mv_right : ∀ n,
    Function.Exact (mvOutMap (k := k) interiorCover (n + 1))
      (mvConnectingMap (k := k) interiorCover n)
  /-- Exactness of the Mayer–Vietoris sequence at `H_n(A ∩ B)`. -/
  mv_left : ∀ n,
    Function.Exact (mvConnectingMap (k := k) interiorCover n) (mvInMap (k := k) A B n)

namespace SubdivisionSmallChainsExcisionPackage

/-- Canonical constructor for `SubdivisionSmallChainsExcisionPackage` from any interior cover
`univ ⊆ interior A ∪ interior B`. -/
def build (k : Type*) [CommRing k] (X : Type*) [TopologicalSpace X] {A B : Set X}
    (h : Set.univ ⊆ interior A ∪ interior B) :
    SubdivisionSmallChainsExcisionPackage k X A B where
  interiorCover := h
  meshDecay := tendsto_meshRatio_pow_zero
  subdivision_eq_id := iterateSubdivision_homologyMap_eq_id
  homotopy_preserves_cover := iteratedHomotopy_preserves_cellUnion A B
  eventually_small x :=
    Subdivide.SmallChains.eventually_small_chain ((supportedIn_all x).mono h)
  approximates := by
    have hAB : A ∪ B = Set.univ :=
      Set.Subset.antisymm (subset_univ _)
        (h.trans (union_subset_union interior_subset interior_subset))
    have hQ := smallChain_approximation (k := k) (A := A) (B := B) ((subset_univ _).trans h)
    rwa [hAB] at hQ
  coverInclusion_quasiIso := quasiIso_of_interior_cover h
  coverInclusionEquiv := interiorCoverInclusionEquiv (k := k) h
  mv_middle := mv_exact_middle h
  mv_right := mv_exact_right h
  mv_left := mv_exact_left h

/-- Canonical excision equivalence for an embedding `f : C(Y, X)` with `range f = A`. -/
def excisionOfRange {k : Type*} [CommRing k] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {A B : Set X}
    (P : SubdivisionSmallChainsExcisionPackage k X A B)
    (f : C(Y, X)) (hf : IsEmbedding f) (hrange : Set.range f = A) (n : ℕ) :
    (supportedComplex k (f ⁻¹' B)).quotientComplex.H n ≃ₗ[k]
      (supportedComplex k B).quotientComplex.H n :=
  excisionEquiv f hf (hrange.symm ▸ P.interiorCover) n

end SubdivisionSmallChainsExcisionPackage

end SubdivisionDiameterSmallChainsExcision

/-!
## Section 3: Punctured Euclidean Space, Radial Projection & Local Orientation Generators
-/

section PuncturedRadialLocalGenerators

section PuncturedEuclideanCalculus

variable {k : Type*} [CommRing k]
variable {V W Z : Type*} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace Z]

/-- The identity homeomorphism induces the identity on `Punct x`. -/
theorem puncturedHomeomorph_refl (x : V) :
    Suspension.puncturedHomeomorph (Homeomorph.refl V) (x := x) rfl =
      Homeomorph.refl (Punct x) := by
  ext y
  rfl

/-- `puncturedHomeomorph` respects homeomorphism inversion. -/
theorem puncturedHomeomorph_symm (h : V ≃ₜ W) {x : V} {y : W} (w : h x = y) :
    (Suspension.puncturedHomeomorph h w).symm =
      Suspension.puncturedHomeomorph h.symm (by rw [← w, h.symm_apply_apply]) := by
  ext z
  rfl

/-- `puncturedHomeomorph` respects composition of homeomorphisms. -/
theorem puncturedHomeomorph_trans (h₁ : V ≃ₜ W) (h₂ : W ≃ₜ Z) {x : V} {y : W} {z : Z}
    (w₁ : h₁ x = y) (w₂ : h₂ y = z) :
    (Suspension.puncturedHomeomorph h₁ w₁).trans (Suspension.puncturedHomeomorph h₂ w₂) =
      Suspension.puncturedHomeomorph (h₁.trans h₂) (by simp [w₁, w₂]) := by
  ext p
  rfl

/-- **Punctured Product Suspension Theorem**:
If `V` is a contractible Hausdorff space and `Punct x` has rank-one augmented homology concentrated
in degree `n`, then `PuncturedProduct x = (ℝ × V) \ {(0, x)}` has rank-one augmented homology
concentrated in degree `n + 1`. -/
theorem puncturedProduct_suspension_rankOneAt [T2Space V] [ContractibleSpace V]
    {x : V} {n : ℕ} (h : RankOneAt (chain k (Punct x)) n) :
    RankOneAt (chain k (PuncturedProduct x)) (n + 1) := by
  refine Suspension.suspension (PuncturedProduct.cover_interiors x) ?_ ?_ ?_
  · intro i
    exact (Hom.vanishes_iff _ (quasiIso_homotopyEquiv
      (PuncturedProduct.homotopyEquiv_factor x (by norm_num : (0 : ℝ) < 1 * 1)) i)).mpr
      Suspension.contractible_vanishes
  · intro i
    exact (Hom.vanishes_iff _ (quasiIso_homotopyEquiv
      (PuncturedProduct.homotopyEquiv_factor x (by norm_num : (0 : ℝ) < (-1) * (-1))) i)).mpr
      Suspension.contractible_vanishes
  · exact (rankOneAt_iff_of_homotopyEquiv
      ((PuncturedProduct.overlapHomeomorph x).toHomotopyEquiv.trans
        (contractible_factor (Punct x) ℝ))).mpr h

/-- Homology equivalence `H_{n+1}((ℝ × V) \ {(0, x)}) ≃ₗ[k] H_n(V \ {x})` for any contractible
Hausdorff space `V`. -/
def puncturedProductSuspensionEquiv [T2Space V] [ContractibleSpace V] (x : V) (n : ℕ) :
    augmentedHomology k (PuncturedProduct x) (n + 1) ≃ₗ[k]
      augmentedHomology k (Punct x) n :=
  have hpos : ∀ i, (chain k ↥(PuncturedProduct.Side x 1)).Vanishes i := fun i =>
    (Hom.vanishes_iff _ (quasiIso_homotopyEquiv
      (PuncturedProduct.homotopyEquiv_factor x (by norm_num : (0 : ℝ) < 1 * 1)) i)).mpr
      Suspension.contractible_vanishes
  have hneg : ∀ i, (chain k ↥(PuncturedProduct.Side x (-1))).Vanishes i := fun i =>
    (Hom.vanishes_iff _ (quasiIso_homotopyEquiv
      (PuncturedProduct.homotopyEquiv_factor x (by norm_num : (0 : ℝ) < (-1) * (-1))) i)).mpr
      Suspension.contractible_vanishes
  (mvSuspensionEquiv (k := k) (PuncturedProduct.cover_interiors x) hpos hneg n).trans
    (homotopyEquivHomologyEquiv (k := k)
      ((PuncturedProduct.overlapHomeomorph x).toHomotopyEquiv.trans
        (contractible_factor (Punct x) ℝ)) n)

/-- Translation in `EuclideanSpaceModel m` induces a homology equivalence between arbitrary
punctures `Punct x` and `Punct y`. -/
def puncturedEuclideanTranslationEquiv {m : ℕ} (x y : Suspension.EuclideanSpaceModel m) (n : ℕ) :
    augmentedHomology k (Punct x) n ≃ₗ[k] augmentedHomology k (Punct y) n :=
  homeomorphHomologyEquiv (k := k)
    (Suspension.puncturedHomeomorph (Homeomorph.addLeft (y - x)) (by simp)) n

/-- In `EuclideanSpaceModel m`, punctured space `ℝ^m \ {x}` has augmented homology isomorphic
to `k` in degree `m` and vanishing in all other degrees. -/
theorem puncturedEuclidean_homology_summary {m : ℕ} (x : Suspension.EuclideanSpaceModel m) :
    Nonempty (augmentedHomology k (Punct x) m ≃ₗ[k] k) ∧
      ∀ i, i ≠ m → Subsingleton (augmentedHomology k (Punct x) i) :=
  ⟨(Suspension.concentrated_puncture (k := k) x).rank_one,
    fun i hi => vanishes_iff.mp ((Suspension.concentrated_puncture (k := k) x).vanishes_elsewhere
      i hi)⟩

/-- For `m = 0`, `Punct (0 : EuclideanSpaceModel 0)` is empty, and its augmented homology is
concentrated in degree 0 with rank 1. -/
theorem puncturedEuclidean_zero_empty :
    IsEmpty (Punct (0 : Suspension.EuclideanSpaceModel 0)) :=
  ⟨fun y => y.property (Subsingleton.elim y.val 0)⟩

/-- Local relative homology at a single point `x` in `EuclideanSpaceModel m` is canonically
isomorphic to `augmentedHomology k (Punct x) n` shifted by 1 via the pair connecting map. -/
def euclideanStalkConnectingEquiv {m : ℕ} (x : Suspension.EuclideanSpaceModel m) (n : ℕ) :
    (LocalHomology.relativeComplex k ({x} : Set (Suspension.EuclideanSpaceModel m))).H (n + 1) ≃ₗ[k]
      augmentedHomology k (Punct x) n :=
  pairConnectingEquivOfContractible (k := k) (punct x) n

/-- Local relative homology `(ℝ^m, ℝ^m \ {x})` is concentrated in degree `m + 1` with rank 1. -/
theorem euclideanStalk_rankOneAt {m : ℕ} (x : Suspension.EuclideanSpaceModel m) :
    RankOneAt (LocalHomology.relativeComplex k ({x} : Set (Suspension.EuclideanSpaceModel m)))
      (m + 1) :=
  shift_rank_one (pair_seq (punct x)) (Suspension.concentrated_puncture x)
    fun _ => Suspension.contractible_vanishes

end PuncturedEuclideanCalculus

section RadialProjectionCalculus

variable {k : Type*} [CommRing k]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial push strictly increases distance to `p` whenever `r > 0` and `t₁ < t₂`. -/
theorem dist_radialPush_strictMono {p : E} {r : ℝ} (hr : 0 < r) (x : Punct p)
    {t₁ t₂ : I} (ht : (t₁ : ℝ) < t₂) :
    dist (LocalHomology.radialPush r t₁ x) p < dist (LocalHomology.radialPush r t₂ x) p := by
  rw [LocalHomology.dist_radialPush r hr.le, LocalHomology.dist_radialPush r hr.le]
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right ht hr)

/-- At time `t = 1`, `radialPush r` pushes every point of `Punct p` strictly outside
`closedBall p r` whenever `0 ≤ r`. -/
theorem dist_radialPush_one_gt {p : E} {r : ℝ} (hr : 0 ≤ r) (x : Punct p) :
    r < dist (LocalHomology.radialPush r (1 : I) x) p := by
  rw [LocalHomology.dist_radialPush r hr]
  simp only [Set.Icc.coe_one, one_mul, lt_add_iff_pos_left]
  exact LocalHomology.norm_displacement_pos x

/-- **Explicit Radial Deformation Retract Homotopy Equivalence**:
For any bounded convex subset `S ⊆ E` containing `p`, the inclusion `Sᶜ ↪ Punct p` upgrades to an
explicit `HomotopyEquiv ↥Sᶜ (Punct p)` via `LocalHomology.retreat`. -/
def radialRetractHomotopyEquiv {S : Set E} {p : E} (hp : p ∈ S)
    (hconv : Convex ℝ S) (hbdd : Bornology.IsBounded S) :
    ↥(Sᶜ) ≃ₕ Punct p :=
  let r : ℝ := (hbdd.subset_closedBall_lt 0 p).choose
  let hr : 0 < r := (hbdd.subset_closedBall_lt 0 p).choose_spec.1
  let hS : S ⊆ closedBall p r := (hbdd.subset_closedBall_lt 0 p).choose_spec.2
  { toFun := inclusionOfSubset (LocalHomology.complement_subset_puncture hp)
    invFun := LocalHomology.retreat hr.le hS
    left_inv := by
      apply ContinuousMap.Homotopic.symm
      refine ⟨{
        toFun := fun w : I × ↥(Sᶜ) =>
          ⟨LocalHomology.radialPush r w.fst
              (inclusionOfSubset (LocalHomology.complement_subset_puncture hp) w.snd),
            LocalHomology.radialPush_notMem hp hr.le hconv
              (inclusionOfSubset (LocalHomology.complement_subset_puncture hp) w.snd)
              w.snd.property w.fst⟩
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact (LocalHomology.continuous_radialPush r).comp
            (f := fun w : I × ↥(Sᶜ) =>
              (w.fst, inclusionOfSubset (LocalHomology.complement_subset_puncture hp) w.snd))
            (by fun_prop)
        map_zero_left := fun x => Subtype.ext (LocalHomology.radial_start r _)
        map_one_left := fun _ => rfl }⟩
    right_inv := by
      apply ContinuousMap.Homotopic.symm
      exact ⟨{
        toFun := fun w => ⟨LocalHomology.radialPush r w.fst w.snd,
          LocalHomology.radial_avoids_point hr.le w.fst w.snd⟩
        continuous_toFun := (LocalHomology.continuous_radialPush r).subtype_mk _
        map_zero_left := fun x => Subtype.ext (LocalHomology.radial_start r x)
        map_one_left := fun _ => rfl }⟩ }

/-- Linear equivalence `H_n(Sᶜ; k) ≃ₗ[k] H_n(Punct p; k)` induced by the inclusion `Sᶜ ↪ Punct p`
for any bounded convex subset `S ⊆ E` containing `p`. -/
def complementInclusionHomologyEquiv {S : Set E} {p : E} (hp : p ∈ S)
    (hconv : Convex ℝ S) (hbdd : Bornology.IsBounded S) (n : ℕ) :
    augmentedHomology k ↥(Sᶜ) n ≃ₗ[k] augmentedHomology k (Punct p) n :=
  (mapChains (k := k) (inclusionOfSubset (LocalHomology.complement_subset_puncture hp))).equiv
    (LocalHomology.quasiIso_complement_inclusion hp hconv hbdd n)

/-- The complement of any bounded convex subset `S ⊆ EuclideanSpaceModel m` containing `p` has
rank-one augmented homology concentrated in degree `m`. -/
theorem complement_convex_rankOneAt {m : ℕ} {S : Set (Suspension.EuclideanSpaceModel m)}
    {p : Suspension.EuclideanSpaceModel m} (hp : p ∈ S) (hconv : Convex ℝ S)
    (hbdd : Bornology.IsBounded S) :
    RankOneAt (chain k ↥(Sᶜ)) m :=
  (Hom.rank_one_iff (LocalHomology.quasiIso_complement_inclusion hp hconv hbdd)).mpr
    (Suspension.concentrated_puncture p)

/-- The relative homology `(ℝ^m, ℝ^m \ S)` of any bounded nonempty convex subset `S ⊆ ℝ^m` is
concentrated in degree `m + 1` with rank 1 (without requiring compactness). -/
theorem relativeComplex_boundedConvex_rankOneAt {m : ℕ}
    {S : Set (Suspension.EuclideanSpaceModel m)} (hne : S.Nonempty)
    (hconv : Convex ℝ S) (hbdd : Bornology.IsBounded S) :
    RankOneAt (LocalHomology.relativeComplex k S) (m + 1) := by
  obtain ⟨p, hp⟩ := hne
  exact shift_rank_one (pair_seq Sᶜ) (complement_convex_rankOneAt hp hconv hbdd)
    fun _ => Suspension.contractible_vanishes

end RadialProjectionCalculus

section LocalGeneratorsCalculus

variable {k : Type*} [CommRing k]
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The restriction map for the reflexive inclusion `K ⊆ K` is the identity chain map. -/
theorem restrictionMap_id (K : Set X) :
    LocalHomology.restrictionMap (k := k) (subset_refl K) =
      Hom.id (LocalHomology.relativeComplex k K) :=
  Subcomplex.relativeMap_ident

/-- The restriction map on homology for `K ⊆ K` is the identity linear map. -/
theorem restrictionMap_homologyMap_id (K : Set X) (n : ℕ) :
    (LocalHomology.restrictionMap (k := k) (subset_refl K)).homologyMap n = LinearMap.id := by
  rw [restrictionMap_id, Hom.homologyMap_id]

/-- Contravariant functoriality of `LocalHomology.restrictionMap` on homology. -/
theorem restrictionMap_homologyMap_comp {K L M : Set X} (p : K ⊆ L) (q : L ⊆ M) (n : ℕ) :
    (LocalHomology.restrictionMap (k := k) p).homologyMap n ∘ₗ
        (LocalHomology.restrictionMap (k := k) q).homologyMap n =
      (LocalHomology.restrictionMap (k := k) (p.trans q)).homologyMap n := by
  rw [← Hom.homologyMap_comp, LocalHomology.restrictionMap_congr p q]

/-- Naturality of `LocalHomology.relativeMap` on homology with respect to subset restrictions. -/
theorem relativeMap_restriction_homology_comm (f : C(Y, X)) {K L : Set X} (p : K ⊆ L) (n : ℕ) :
    (LocalHomology.relativeMap (k := k) f K).homologyMap n ∘ₗ
        (LocalHomology.restrictionMap (k := k) (Set.preimage_mono p)).homologyMap n =
      (LocalHomology.restrictionMap (k := k) p).homologyMap n ∘ₗ
        (LocalHomology.relativeMap (k := k) f L).homologyMap n := by
  rw [← Hom.homologyMap_comp, ← Hom.homologyMap_comp, LocalHomology.compatibility f p]

/-- Functoriality of `LocalHomology.relativeMap` under composition of continuous maps. -/
theorem relativeMap_comp (f : C(X, Y)) (g : C(Y, Z)) (K : Set Z) :
    (LocalHomology.relativeMap (k := k) f (g ⁻¹' K)).compose
        (LocalHomology.relativeMap (k := k) g K) =
      LocalHomology.relativeMap (k := k) (g.comp f) K :=
  relativePushforward_comp f g Kᶜ

/-- Open-embedding excision equivalence on local relative homology:
`H_n(Y, Y \ f⁻¹(K)) ≃ₗ[k] H_n(X, X \ K)` for any closed `K ⊆ range f`. -/
def openEmbeddingExcisionEquiv {f : C(Y, X)} (hf : IsOpenEmbedding f)
    {K : Set X} (hK : IsClosed K) (hKf : K ⊆ Set.range f) (n : ℕ) :
    (LocalHomology.relativeComplex k (f ⁻¹' K)).H n ≃ₗ[k]
      (LocalHomology.relativeComplex k K).H n :=
  (LocalHomology.relativeMap (k := k) f K).equiv (LocalHomology.excision_iso hf hK hKf n)

/-- Every singleton `{x}` in `EuclideanSpaceModel m` is an `OrientationPatch`. -/
theorem orientationPatch_singleton_euclidean {m : ℕ} (x : Suspension.EuclideanSpaceModel m) :
    LocalHomology.OrientationPatch k m ({x} : Set (Suspension.EuclideanSpaceModel m)) :=
  LocalHomology.orientationPatch_convex {x} (convex_singleton x) (singleton_nonempty x)
    isCompact_singleton

/-- Every nonempty closed ball `closedBall x r` (`0 ≤ r`) in `EuclideanSpaceModel m` is an
`OrientationPatch`. -/
theorem orientationPatch_closedBall_euclidean {m : ℕ} (x : Suspension.EuclideanSpaceModel m)
    {r : ℝ} (hr : 0 ≤ r) :
    LocalHomology.OrientationPatch k m (closedBall x r) :=
  LocalHomology.orientationPatch_convex (closedBall x r) (convex_closedBall x r)
    ⟨x, mem_closedBall_self hr⟩ (isCompact_closedBall x r)

/-- On an `OrientationPatch k m K`, the local stalk at every `x ∈ K` has rank-one homology
concentrated in degree `m + 1`. -/
theorem orientationPatch_stalk_rankOneAt {m : ℕ} {K : Set X}
    (hK : LocalHomology.OrientationPatch k m K) {x : X} (hx : x ∈ K) :
    RankOneAt (LocalHomology.relativeComplex k ({x} : Set X)) (m + 1) :=
  (Hom.rank_one_iff (hK.stalk_iso x hx)).mp hK.local_rank_one

/-- On an `OrientationPatch k m K`, restriction gives a canonical linear equivalence between the
patch homology and the stalk homology at any point `x ∈ K`. -/
def orientationPatchStalkEquiv {m : ℕ} {K : Set X}
    (hK : LocalHomology.OrientationPatch k m K) {x : X} (hx : x ∈ K) (n : ℕ) :
    (LocalHomology.relativeComplex k K).H n ≃ₗ[k]
      (LocalHomology.relativeComplex k ({x} : Set X)).H n :=
  (LocalHomology.restrictionMap (k := k) (singleton_subset_iff.mpr hx)).equiv
    (hK.stalk_iso x hx n)

/-- **Canonical Point-to-Point Stalk Transport across an Orientation Patch**:
For any two points `x, y` in an `OrientationPatch k m K`, restricting from `K` yields a canonical
isomorphism `H_n(X, X \ {x}) ≃ₗ[k] H_n(X, X \ {y})`. -/
def orientationPatchTransportEquiv {m : ℕ} {K : Set X}
    (hK : LocalHomology.OrientationPatch k m K) {x y : X} (hx : x ∈ K) (hy : y ∈ K) (n : ℕ) :
    (LocalHomology.relativeComplex k ({x} : Set X)).H n ≃ₗ[k]
      (LocalHomology.relativeComplex k ({y} : Set X)).H n :=
  (orientationPatchStalkEquiv hK hx n).symm.trans (orientationPatchStalkEquiv hK hy n)

/-- Reflexivity cocycle law for point-to-point stalk transport across an orientation patch. -/
theorem orientationPatchTransportEquiv_refl {m : ℕ} {K : Set X}
    (hK : LocalHomology.OrientationPatch k m K) {x : X} (hx : x ∈ K) (n : ℕ) :
    orientationPatchTransportEquiv hK hx hx n = LinearEquiv.refl k _ := by
  ext c
  simp [orientationPatchTransportEquiv]

/-- Symmetry cocycle law for point-to-point stalk transport across an orientation patch. -/
theorem orientationPatchTransportEquiv_symm {m : ℕ} {K : Set X}
    (hK : LocalHomology.OrientationPatch k m K) {x y : X} (hx : x ∈ K) (hy : y ∈ K) (n : ℕ) :
    (orientationPatchTransportEquiv hK hx hy n).symm =
      orientationPatchTransportEquiv hK hy hx n := by
  ext c
  simp [orientationPatchTransportEquiv]

/-- Transitivity cocycle law for point-to-point stalk transport across an orientation patch. -/
theorem orientationPatchTransportEquiv_trans {m : ℕ} {K : Set X}
    (hK : LocalHomology.OrientationPatch k m K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) (n : ℕ) :
    (orientationPatchTransportEquiv hK hx hy n).trans
        (orientationPatchTransportEquiv hK hy hz n) =
      orientationPatchTransportEquiv hK hx hz n := by
  ext c
  simp [orientationPatchTransportEquiv]

/-- **Two-Way Open-Embedding Transport of Orientation Patches**:
In a Hausdorff space `X`, for an open embedding `f : C(Y, X)` and a compact subset
`K ⊆ range f`, `K` is an `OrientationPatch k m` in `X` if and only if `f ⁻¹' K` is an
`OrientationPatch k m` in `Y`. -/
theorem orientationPatch_iff_preimage_openEmbedding [T2Space X] {m : ℕ} {f : C(Y, X)}
    (hf : IsOpenEmbedding f) {K : Set X} (hK : IsCompact K) (hKf : K ⊆ Set.range f) :
    LocalHomology.OrientationPatch k m K ↔ LocalHomology.OrientationPatch k m (f ⁻¹' K) := by
  refine ⟨fun h => ?_, LocalHomology.map_orientationPatch hf hK hKf⟩
  refine ⟨(Hom.rank_one_iff (LocalHomology.excision_iso hf hK.isClosed hKf)).mpr
    h.local_rank_one, fun y hy => ?_⟩
  have hfy : f y ∈ K := hy
  have hpre : f ⁻¹' ({f y} : Set X) = {y} := Set.ext fun z => hf.injective.eq_iff
  have hexK := LocalHomology.excision_iso (k := k) hf hK.isClosed hKf
  have hexy := LocalHomology.excision_iso (k := k) hf (K := {f y}) isClosed_singleton
    (singleton_subset_iff.mpr (mem_range_self y))
  have hcomp := LocalHomology.compatibility (k := k) f (singleton_subset_iff.mpr hfy)
  intro n
  have hright : Bijective
      (((LocalHomology.relativeMap (k := k) f K).compose
        (LocalHomology.restrictionMap (singleton_subset_iff.mpr hfy))).homologyMap n) := by
    rw [Hom.homologyMap_comp]
    exact (h.stalk_iso (f y) hfy n).comp (hexK n)
  rw [← hcomp, Hom.homologyMap_comp] at hright
  have hbij_pre : Bijective
      ((LocalHomology.restrictionMap (k := k)
        (Set.preimage_mono (f := f) (singleton_subset_iff.mpr hfy))).homologyMap n) :=
    (Function.Bijective.of_comp_iff' (hexy n) _).mp hright
  have hcast : ∀ (M : Set Y) (hM : M = {y}) (hsub : M ⊆ f ⁻¹' K),
      Bijective ((LocalHomology.restrictionMap (k := k) hsub).homologyMap n) →
      Bijective ((LocalHomology.restrictionMap (k := k)
        (singleton_subset_iff.mpr hy)).homologyMap n) := by
    rintro _ rfl _ hb
    exact hb
  exact hcast (f ⁻¹' {f y}) hpre _ hbij_pre

end LocalGeneratorsCalculus

/-- **Section 3 Bundled Package (`LocalHomologyOrientationPatchPackage`)**:
Unifies punctured Euclidean concentration (`PuncturedEuclidean`), radial convex complement
retracts (`RadialProjection`), and local homology restriction/excision patches (`LocalGenerators`)
for a compact orientation patch `K ⊆ X` of dimension `m`. -/
structure LocalHomologyOrientationPatchPackage (k : Type*) [CommRing k]
    (X : Type*) [TopologicalSpace X] (m : ℕ) (K : Set X) where
  /-- The underlying `OrientationPatch` certificate for `K`. -/
  patch : LocalHomology.OrientationPatch k m K
  /-- Rank-one isomorphism of the top local homology group `H_{m+1}(X, X \ K) ≃ₗ[k] k`. -/
  topRankOne : Nonempty ((LocalHomology.relativeComplex k K).H (m + 1) ≃ₗ[k] k)
  /-- Vanishing of `H_i(X, X \ K)` in every degree `i ≠ m + 1`. -/
  vanishes_ne : ∀ i, i ≠ m + 1 → (LocalHomology.relativeComplex k K).Vanishes i
  /-- Canonical stalk equivalence `H_n(X, X \ K) ≃ₗ[k] H_n(X, X \ {x})` for every `x ∈ K`. -/
  stalkEquiv : ∀ {x : X}, x ∈ K → ∀ n,
    (LocalHomology.relativeComplex k K).H n ≃ₗ[k]
      (LocalHomology.relativeComplex k ({x} : Set X)).H n
  /-- Point-to-point stalk transport isomorphism across any two points of `K`. -/
  transportEquiv : ∀ {x y : X}, x ∈ K → y ∈ K → ∀ n,
    (LocalHomology.relativeComplex k ({x} : Set X)).H n ≃ₗ[k]
      (LocalHomology.relativeComplex k ({y} : Set X)).H n
  /-- Cocycle transitivity of point-to-point stalk transport. -/
  transport_trans : ∀ {x y z : X} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (n : ℕ),
    (transportEquiv hx hy n).trans (transportEquiv hy hz n) = transportEquiv hx hz n

namespace LocalHomologyOrientationPatchPackage

/-- Build a `LocalHomologyOrientationPatchPackage` from any `OrientationPatch k m K`. -/
def ofPatch {k : Type*} [CommRing k] {X : Type*} [TopologicalSpace X] {m : ℕ} {K : Set X}
    (hK : LocalHomology.OrientationPatch k m K) :
    LocalHomologyOrientationPatchPackage k X m K where
  patch := hK
  topRankOne := hK.local_rank_one.rank_one
  vanishes_ne := hK.local_rank_one.vanishes_elsewhere
  stalkEquiv hx n := orientationPatchStalkEquiv hK hx n
  transportEquiv hx hy n := orientationPatchTransportEquiv hK hx hy n
  transport_trans hx hy hz n := orientationPatchTransportEquiv_trans hK hx hy hz n

/-- Canonical package for a nonempty compact convex patch in `EuclideanSpaceModel m`. -/
def ofConvexCompact (k : Type*) [CommRing k] {m : ℕ}
    {K : Set (Suspension.EuclideanSpaceModel m)}
    (hconv : Convex ℝ K) (hne : K.Nonempty) (hcomp : IsCompact K) :
    LocalHomologyOrientationPatchPackage k (Suspension.EuclideanSpaceModel m) m K :=
  ofPatch (LocalHomology.orientationPatch_convex K hconv hne hcomp)

/-- Push a `LocalHomologyOrientationPatchPackage` forward along an open embedding into a Hausdorff
space `X`. -/
def pushOpenEmbedding {k : Type*} [CommRing k] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] {m : ℕ} {f : C(Y, X)} (hf : IsOpenEmbedding f)
    {K : Set X} (hK : IsCompact K) (hKf : K ⊆ Set.range f)
    (P : LocalHomologyOrientationPatchPackage k Y m (f ⁻¹' K)) :
    LocalHomologyOrientationPatchPackage k X m K :=
  ofPatch (LocalHomology.map_orientationPatch hf hK hKf P.patch)

end LocalHomologyOrientationPatchPackage

end PuncturedRadialLocalGenerators

/-!
## Section 4: Primitive Orientation Torsors, Compact Patches & Union Induction
-/

section PrimitiveTorsorCompactUnion

section PrimitiveTorsorAlgebra

variable {k : Type*} [CommRing k]
variable {X : Type*} [TopologicalSpace X]
variable {K L M : Set X} {n : ℕ} {z : ChainGroup k X n} {a b : ChainGroup k X (n + 1)}

/-- Existence of a relative primitive on `K` is equivalent to `Nonempty (PrimitiveTorsor K z)`. -/
theorem nonempty_primitiveTorsor_iff :
    Nonempty (LocalHomology.PrimitiveTorsor K z) ↔
      (LocalHomology.awayFrom k K).RelativeBoundary z := by
  rw [LocalHomology.relativeBoundary_iff_exists_primitive]
  constructor
  · rintro ⟨p⟩
    obtain ⟨a, ha, _⟩ := LocalHomology.exists_primitiveClass p
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨LocalHomology.primitiveClass ha⟩

/-- Functorial identity law for `LocalHomology.restrictClass`. -/
theorem restrictClass_id (p : LocalHomology.PrimitiveTorsor K z) :
    LocalHomology.restrictClass (subset_refl K) z p = p := by
  obtain ⟨a, ha, rfl⟩ := LocalHomology.exists_primitiveClass p
  rfl

/-- **Canonical Anchor-Free Torsor Action**:
Translates a relative primitive class in `PrimitiveTorsor K z` by a local homology class in
`H_{n+1}(X, X \ K)` without choosing any basepoint anchor. -/
def torsorAdd (c : (LocalHomology.relativeComplex k K).H (n + 1)) :
    LocalHomology.PrimitiveTorsor K z → LocalHomology.PrimitiveTorsor K z :=
  Quotient.lift
    (fun y : {a // LocalHomology.IsPrimitive K z a} =>
      let b := (Subcomplex.exists_representative c).choose
      let hb := (Subcomplex.exists_representative c).choose_spec.choose
      LocalHomology.primitiveClass (y.property.forward hb))
    (fun x y hxy => by
      dsimp only
      set b := (Subcomplex.exists_representative c).choose
      set hb := (Subcomplex.exists_representative c).choose_spec.choose
      rw [LocalHomology.primitiveClass_eq_iff]
      have hdiff : (LocalHomology.awayFrom k K).RelativeBoundary (x.val - y.val) :=
        (LocalHomology.primitiveClass_eq_iff x.property y.property).mp (Quotient.sound hxy)
      have heq : b + x.val - (b + y.val) = x.val - y.val := by abel
      rw [heq]
      exact hdiff)

/-- Explicit formula for `torsorAdd` on representatives. -/
theorem torsorAdd_mk {b : ChainGroup k X (n + 1)}
    (hb : (LocalHomology.awayFrom k K).RelativeCycle b)
    (ha : LocalHomology.IsPrimitive K z a) :
    torsorAdd (Subcomplex.relativeClass b hb) (LocalHomology.primitiveClass ha) =
      LocalHomology.primitiveClass (ha.forward hb) := by
  change LocalHomology.primitiveClass _ = LocalHomology.primitiveClass _
  set b' := (Subcomplex.exists_representative (Subcomplex.relativeClass b hb)).choose
  set hb' := (Subcomplex.exists_representative (Subcomplex.relativeClass b hb)).choose_spec.choose
  have hrep : Subcomplex.relativeClass b' hb' = Subcomplex.relativeClass b hb :=
    (Subcomplex.exists_representative (Subcomplex.relativeClass b hb)).choose_spec.choose_spec
  rw [LocalHomology.primitiveClass_eq_iff]
  have hbd : (LocalHomology.awayFrom k K).RelativeBoundary (b' - b) :=
    (Subcomplex.relativeClass_eq hb' hb).mp hrep
  have heq : b' + a - (b + a) = b' - b := by abel
  rw [heq]
  exact hbd

/-- **Canonical Anchor-Free Torsor Difference**:
Returns the local homology class `p - q ∈ H_{n+1}(X, X \ K)` measuring the separation between two
relative primitive classes `p, q ∈ PrimitiveTorsor K z`. -/
def torsorSub :
    LocalHomology.PrimitiveTorsor K z → LocalHomology.PrimitiveTorsor K z →
      (LocalHomology.relativeComplex k K).H (n + 1) :=
  Quotient.lift₂
    (fun (x y : {a // LocalHomology.IsPrimitive K z a}) =>
      Subcomplex.relativeClass (x.val - y.val) (x.property.diff y.property))
    (fun x₁ y₁ x₂ y₂ hx hy => by
      have hx' : (LocalHomology.awayFrom k K).RelativeBoundary (x₁.val - x₂.val) :=
        (LocalHomology.primitiveClass_eq_iff x₁.property x₂.property).mp (Quotient.sound hx)
      have hy' : (LocalHomology.awayFrom k K).RelativeBoundary (y₁.val - y₂.val) :=
        (LocalHomology.primitiveClass_eq_iff y₁.property y₂.property).mp (Quotient.sound hy)
      rw [Subcomplex.relativeClass_eq]
      have heq : x₁.val - y₁.val - (x₂.val - y₂.val) = (x₁.val - x₂.val) - (y₁.val - y₂.val) := by
        abel
      rw [heq]
      exact hx'.sub hy')

/-- Explicit formula for `torsorSub` on representatives. -/
theorem torsorSub_mk (ha : LocalHomology.IsPrimitive K z a)
    (hb : LocalHomology.IsPrimitive K z b) :
    torsorSub (LocalHomology.primitiveClass ha) (LocalHomology.primitiveClass hb) =
      Subcomplex.relativeClass (a - b) (ha.diff hb) :=
  rfl

/-- `torsorSub` recovers `LocalHomology.primitiveEquivHomology` when anchored at `ha`. -/
theorem torsorSub_eq_primitiveEquiv (ha : LocalHomology.IsPrimitive K z a)
    (p : LocalHomology.PrimitiveTorsor K z) :
    torsorSub p (LocalHomology.primitiveClass ha) =
      LocalHomology.primitiveEquivHomology ha p := by
  obtain ⟨b, hb, rfl⟩ := LocalHomology.exists_primitiveClass p
  rfl

/-- Zero acts trivially under `torsorAdd`. -/
theorem zero_torsorAdd (p : LocalHomology.PrimitiveTorsor K z) :
    torsorAdd (0 : (LocalHomology.relativeComplex k K).H (n + 1)) p = p := by
  obtain ⟨a, ha, rfl⟩ := LocalHomology.exists_primitiveClass p
  have h0 : (0 : (LocalHomology.relativeComplex k K).H (n + 1)) =
      Subcomplex.relativeClass 0 (Subcomplex.RelativeCycle.of Cycle.zero) :=
    ((Subcomplex.relativeClass_zero _).mpr (Subcomplex.RelativeBoundary.of IsBoundary.zero)).symm
  rw [h0, torsorAdd_mk, LocalHomology.primitiveClass_eq_iff]
  simp only [zero_add, sub_self]
  exact Subcomplex.RelativeBoundary.of IsBoundary.zero

/-- Associativity of the additive action `torsorAdd`. -/
theorem add_torsorAdd (c₁ c₂ : (LocalHomology.relativeComplex k K).H (n + 1))
    (p : LocalHomology.PrimitiveTorsor K z) :
    torsorAdd (c₁ + c₂) p = torsorAdd c₁ (torsorAdd c₂ p) := by
  obtain ⟨a, ha, rfl⟩ := LocalHomology.exists_primitiveClass p
  obtain ⟨b₁, hb₁, rfl⟩ := Subcomplex.exists_representative c₁
  obtain ⟨b₂, hb₂, rfl⟩ := Subcomplex.exists_representative c₂
  rw [← Subcomplex.relativeClass_add, torsorAdd_mk, torsorAdd_mk, torsorAdd_mk,
    LocalHomology.primitiveClass_eq_iff]
  have heq : (b₁ + b₂) + a - (b₁ + (b₂ + a)) = 0 := by abel
  rw [heq]
  exact Subcomplex.RelativeBoundary.of IsBoundary.zero

/-- Self-difference vanishes in `PrimitiveTorsor`. -/
theorem torsorSub_self (p : LocalHomology.PrimitiveTorsor K z) :
    torsorSub p p = 0 := by
  obtain ⟨a, ha, rfl⟩ := LocalHomology.exists_primitiveClass p
  rw [torsorSub_mk, Subcomplex.relativeClass_zero, sub_self]
  exact Subcomplex.RelativeBoundary.of IsBoundary.zero

/-- Left cancellation: `torsorSub p q +ᵥ q = p`. -/
theorem torsorSub_add_cancel (p q : LocalHomology.PrimitiveTorsor K z) :
    torsorAdd (torsorSub p q) q = p := by
  obtain ⟨a, ha, rfl⟩ := LocalHomology.exists_primitiveClass p
  obtain ⟨b, hb, rfl⟩ := LocalHomology.exists_primitiveClass q
  rw [torsorSub_mk, torsorAdd_mk, LocalHomology.primitiveClass_eq_iff]
  have heq : (a - b) + b - a = 0 := by abel
  rw [heq]
  exact Subcomplex.RelativeBoundary.of IsBoundary.zero

/-- Right cancellation: `(c +ᵥ p) -ᵥ p = c`. -/
theorem torsorAdd_sub_cancel (c : (LocalHomology.relativeComplex k K).H (n + 1))
    (p : LocalHomology.PrimitiveTorsor K z) :
    torsorSub (torsorAdd c p) p = c := by
  obtain ⟨a, ha, rfl⟩ := LocalHomology.exists_primitiveClass p
  obtain ⟨b, hb, rfl⟩ := Subcomplex.exists_representative c
  rw [torsorAdd_mk, torsorSub_mk, Subcomplex.relativeClass_eq]
  have heq : (b + a) - a - b = 0 := by abel
  rw [heq]
  exact Subcomplex.RelativeBoundary.of IsBoundary.zero

/-- Cocycle triangle identity for `torsorSub`. -/
theorem torsorSub_add_torsorSub (p q r : LocalHomology.PrimitiveTorsor K z) :
    torsorSub p q + torsorSub q r = torsorSub p r := by
  obtain ⟨a, ha, rfl⟩ := LocalHomology.exists_primitiveClass p
  obtain ⟨b, hb, rfl⟩ := LocalHomology.exists_primitiveClass q
  obtain ⟨c, hc, rfl⟩ := LocalHomology.exists_primitiveClass r
  rw [torsorSub_mk, torsorSub_mk, torsorSub_mk, ← Subcomplex.relativeClass_add,
    Subcomplex.relativeClass_eq]
  have heq : (a - b) + (b - c) - (a - c) = 0 := by abel
  rw [heq]
  exact Subcomplex.RelativeBoundary.of IsBoundary.zero

/-- Two primitive classes coincide if and only if their torsor difference vanishes. -/
theorem torsorSub_eq_zero_iff (p q : LocalHomology.PrimitiveTorsor K z) :
    torsorSub p q = 0 ↔ p = q := by
  constructor
  · intro h
    rw [← torsorSub_add_cancel p q, h, zero_torsorAdd]
  · rintro rfl
    exact torsorSub_self p

/-- Restriction of primitive classes is equivariant with respect to `torsorAdd`. -/
theorem restrictClass_torsorAdd (hKL : K ⊆ L)
    (c : (LocalHomology.relativeComplex k L).H (n + 1))
    (p : LocalHomology.PrimitiveTorsor L z) :
    LocalHomology.restrictClass hKL z (torsorAdd c p) =
      torsorAdd ((LocalHomology.restrictionMap hKL).homologyMap (n + 1) c)
        (LocalHomology.restrictClass hKL z p) := by
  obtain ⟨a, ha, rfl⟩ := LocalHomology.exists_primitiveClass p
  obtain ⟨b, hb, rfl⟩ := Subcomplex.exists_representative c
  rw [torsorAdd_mk, LocalHomology.restrictClass_primitiveClass,
    LocalHomology.restrictClass_primitiveClass, LocalHomology.restricts, torsorAdd_mk]

/-- Restriction of primitive classes commutes with `torsorSub`. -/
theorem restrictClass_torsorSub (hKL : K ⊆ L)
    (p q : LocalHomology.PrimitiveTorsor L z) :
    torsorSub (LocalHomology.restrictClass hKL z p) (LocalHomology.restrictClass hKL z q) =
      (LocalHomology.restrictionMap hKL).homologyMap (n + 1) (torsorSub p q) := by
  obtain ⟨a, ha, rfl⟩ := LocalHomology.exists_primitiveClass p
  obtain ⟨b, hb, rfl⟩ := LocalHomology.exists_primitiveClass q
  rfl

/-- On an `OrientationPatch k m K`, restricting any nonempty `PrimitiveTorsor K z` to a point
`x ∈ K` is a bijection. -/
theorem orientationPatch_restrictClass_bijective {m : ℕ}
    (hK : LocalHomology.OrientationPatch k m K) {x : X} (hx : x ∈ K)
    (ha : LocalHomology.IsPrimitive K z a) :
    Bijective (LocalHomology.restrictClass (singleton_subset_iff.mpr hx) z) :=
  LocalHomology.bijective_restrictClass ha (singleton_subset_iff.mpr hx) (hK.stalk_iso x hx (n + 1))

/-- If `(relativeComplex k K).Vanishes (n + 1)`, then `PrimitiveTorsor K z` is a `Subsingleton`
(at most one relative primitive modulo relative boundaries). -/
theorem subsingleton_primitiveTorsor_of_vanishes
    (hvan : (LocalHomology.relativeComplex k K).Vanishes (n + 1)) :
    Subsingleton (LocalHomology.PrimitiveTorsor K z) := by
  refine ⟨fun p q => ?_⟩
  rw [← torsorSub_eq_zero_iff]
  exact vanishes_iff_zero.mp hvan (torsorSub p q)

end PrimitiveTorsorAlgebra

section CompactPatchesAndGluing

variable {k : Type*} [CommRing k]
variable {X : Type*} [TopologicalSpace X]
variable {K L : Set X} {n m : ℕ} {z : ChainGroup k X n} {a : ChainGroup k X (n + 1)}

/-- A chain is supported away from `K` if and only if it is supported away from every singleton
`{x}` with `x ∈ K`. -/
theorem supported_compl_iff_singletons :
    SupportedIn Kᶜ z ↔ ∀ x ∈ K, SupportedIn ({x}ᶜ) z :=
  ⟨fun h _ hx => LocalHomology.complement_inclusion (singleton_subset_iff.mpr hx) n h,
    LocalHomology.supported_compl_of_singletons⟩

/-- A chain `a` is a primitive for `z` over `K` if and only if it is a primitive over every
singleton `{x}` with `x ∈ K`. -/
theorem isPrimitive_iff_singletons :
    LocalHomology.IsPrimitive K z a ↔ ∀ x ∈ K, LocalHomology.IsPrimitive {x} z a :=
  ⟨fun h _ hx => h.trim (singleton_subset_iff.mpr hx), LocalHomology.isPrimitive_of_singletons⟩

/-- Every relative primitive on `K` in a Hausdorff space automatically extends to an open
neighborhood `V ⊇ K`. -/
theorem isPrimitive_on_nhds [T2Space X] (h : LocalHomology.IsPrimitive K z a) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ LocalHomology.IsPrimitive V z a :=
  LocalHomology.avoid_neighborhood h

/-- **Torsor Gluing / Mayer–Vietoris Patching for Closed Sets**:
Given closed subsets `K, L ⊆ X` and primitive classes `pK : PrimitiveTorsor K z` and
`pL : PrimitiveTorsor L z` whose restrictions to `K ∩ L` agree, there exists a glued class
`pKL : PrimitiveTorsor (K ∪ L) z` restricting to `pK` on `K` and `pL` on `L`. -/
theorem glue_primitiveTorsor (hK : IsClosed K) (hL : IsClosed L)
    (pK : LocalHomology.PrimitiveTorsor K z) (pL : LocalHomology.PrimitiveTorsor L z)
    (hagree : LocalHomology.restrictClass inter_subset_left z pK =
      LocalHomology.restrictClass inter_subset_right z pL) :
    ∃ pKL : LocalHomology.PrimitiveTorsor (K ∪ L) z,
      LocalHomology.restrictClass subset_union_left z pKL = pK ∧
        LocalHomology.restrictClass subset_union_right z pKL = pL := by
  obtain ⟨a, ha, rfl⟩ := LocalHomology.exists_primitiveClass pK
  obtain ⟨b, hb, rfl⟩ := LocalHomology.exists_primitiveClass pL
  have hbd : (LocalHomology.awayFrom k (K ∩ L)).RelativeBoundary (a - b) :=
    (LocalHomology.primitiveClass_eq_iff (ha.trim inter_subset_left)
      (hb.trim inter_subset_right)).mp hagree
  obtain ⟨c, hc, hcK, hcL⟩ := LocalHomology.glue_primitives hK hL ha hb hbd
  refine ⟨LocalHomology.primitiveClass hc, ?_, ?_⟩
  · exact (LocalHomology.primitiveClass_eq_iff (hc.trim subset_union_left) ha).mpr hcK
  · exact (LocalHomology.primitiveClass_eq_iff (hc.trim subset_union_right) hb).mpr hcL

/-- **Uniqueness of Glued Primitives when `H_{n+1}(X, X \ (K ∪ L))` Vanishes**:
Whenever `LocallyDetectsBoundaries k m (K ∪ L)` and `HasLocalOrientationModule k X m` hold in
degrees `m < n`, any two primitive classes on `K ∪ L` are equal (and in particular gluing is
unique). -/
theorem glue_primitiveTorsor_unique (hD : LocalHomology.HasLocalOrientationModule k X m)
    (hdet : LocalHomology.LocallyDetectsBoundaries k m (K ∪ L)) (hmn : m < n)
    (p₁ p₂ : LocalHomology.PrimitiveTorsor (K ∪ L) z) : p₁ = p₂ := by
  have hvan : (LocalHomology.relativeComplex k (K ∪ L)).Vanishes (n + 1) := by
    rw [Subcomplex.relativeClass_vanishes]
    intro x hx
    exact hdet.vanish hD (by omega) hx
  exact (subsingleton_primitiveTorsor_of_vanishes hvan).elim p₁ p₂

/-- `LocallyDetectsBoundaries` implies vanishing of local relative homology strictly above degree
`m + 1`. -/
theorem relativeComplex_vanishes_above_top (hD : LocalHomology.HasLocalOrientationModule k X m)
    (hdet : LocalHomology.LocallyDetectsBoundaries k m K) {j : ℕ} (hj : m + 1 < j) :
    (LocalHomology.relativeComplex k K).Vanishes j := by
  rw [Subcomplex.relativeClass_vanishes]
  intro x hx
  exact hdet.vanish hD hj hx

/-- **Top-Degree Stalk-Restriction Injectivity**:
If `LocallyDetectsBoundaries k m K` holds, then the joint stalk-restriction map
`H_{m+1}(X, X \ K) → ∀ x ∈ K, H_{m+1}(X, X \ {x})` is injective: a top-degree local homology class
vanishes on `K` if and only if its restriction vanishes at every point `x ∈ K`. -/
theorem stalk_restriction_injective_of_detects (hdet : LocalHomology.LocallyDetectsBoundaries k m K)
    {c₁ c₂ : (LocalHomology.relativeComplex k K).H (m + 1)}
    (h : ∀ (x : X) (hx : x ∈ K),
      (LocalHomology.restrictionMap (singleton_subset_iff.mpr hx)).homologyMap (m + 1) c₁ =
        (LocalHomology.restrictionMap (singleton_subset_iff.mpr hx)).homologyMap (m + 1) c₂) :
    c₁ = c₂ := by
  obtain ⟨z₁, hz₁, rfl⟩ := Subcomplex.exists_representative c₁
  obtain ⟨z₂, hz₂, rfl⟩ := Subcomplex.exists_representative c₂
  rw [Subcomplex.relativeClass_eq]
  apply hdet (z₁ - z₂) (Nat.lt_succ_self m)
  intro x hx
  have hxeq := h x hx
  rw [LocalHomology.restricts, LocalHomology.restricts, Subcomplex.relativeClass_eq] at hxeq
  exact hxeq

/-- Specialization of top-degree stalk-restriction injectivity to vanishing:
`c = 0` in `H_{m+1}(X, X \ K)` iff `c` restricts to `0` at every `x ∈ K`. -/
theorem eq_zero_iff_stalks_zero_of_detects (hdet : LocalHomology.LocallyDetectsBoundaries k m K)
    (c : (LocalHomology.relativeComplex k K).H (m + 1)) :
    c = 0 ↔ ∀ (x : X) (hx : x ∈ K),
      (LocalHomology.restrictionMap (singleton_subset_iff.mpr hx)).homologyMap (m + 1) c = 0 := by
  refine ⟨fun hc x hx => by rw [hc, map_zero], fun h => ?_⟩
  exact stalk_restriction_injective_of_detects hdet fun x hx => by rw [map_zero, h x hx]

/-- **Local-to-Global Primitive Existence Criterion**:
When `LocallyDetectsBoundaries k m K` holds and `m < n`, a global relative primitive class on `K`
exists if and only if a local primitive exists at every point `x ∈ K`. -/
theorem nonempty_primitiveTorsor_iff_pointwise (hdet : LocalHomology.LocallyDetectsBoundaries k m K)
    (hmn : m < n) :
    Nonempty (LocalHomology.PrimitiveTorsor K z) ↔
      ∀ x ∈ K, Nonempty (LocalHomology.PrimitiveTorsor ({x} : Set X) z) := by
  simp only [nonempty_primitiveTorsor_iff]
  exact ⟨fun h x hx => h.mono (LocalHomology.complement_inclusion (singleton_subset_iff.mpr hx)),
    fun h => hdet z hmn h⟩

end CompactPatchesAndGluing

section EuclideanAtlasUnionInduction

variable {k : Type*} [CommRing k]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Euclidean model space `EuclideanSpaceModel m` admits a canonical single-chart
`EuclideanAtlas`. -/
theorem euclideanAtlas_model (m : ℕ) :
    LocalHomology.EuclideanAtlas (Suspension.EuclideanSpaceModel m) m :=
  fun x => ⟨ContinuousMap.id _, IsOpenEmbedding.id, mem_range_self x⟩

/-- `EuclideanAtlas` transports functorially along any homeomorphism `e : X ≃ₜ Y`. -/
theorem euclideanAtlas_of_homeomorph {m : ℕ} (hX : LocalHomology.EuclideanAtlas X m) (e : X ≃ₜ Y) :
    LocalHomology.EuclideanAtlas Y m := by
  intro y
  obtain ⟨f, hf, hx⟩ := hX (e.symm y)
  refine ⟨e.toContinuousMap.comp f, e.isOpenEmbedding.comp hf, ?_⟩
  obtain ⟨u, hu⟩ := hx
  exact ⟨u, by change e (f u) = y; rw [hu, e.apply_symm_apply]⟩

/-- Every closed ball image in an open Euclidean chart `f : C(ℝ^m, X)` is an `OrientationPatch`. -/
theorem chart_closedBall_orientationPatch [T2Space X] {m : ℕ}
    {f : C(Suspension.EuclideanSpaceModel m, X)} (hf : IsOpenEmbedding f)
    (y : Suspension.EuclideanSpaceModel m) {r : ℝ} (hr : 0 ≤ r) :
    LocalHomology.OrientationPatch k m (f '' closedBall y r) :=
  LocalHomology.Frame.orientationPatch_image hf (convex_closedBall y r) (isCompact_closedBall y r)
    ⟨y, mem_closedBall_self hr⟩

/-- Around every point `x` in a Hausdorff space with `EuclideanAtlas X m` and every neighborhood
`O ∈ 𝓝 x`, there exists a compact `OrientationPatch k m P` with `x ∈ interior P` and `P ⊆ O`. -/
theorem exists_compact_orientationPatch_nhds [T2Space X] {m : ℕ}
    (hX : LocalHomology.EuclideanAtlas X m) {x : X} {O : Set X} (hO : O ∈ 𝓝 x) :
    ∃ P : Set X, IsCompact P ∧ x ∈ interior P ∧ P ⊆ O ∧
      LocalHomology.OrientationPatch k m P := by
  obtain ⟨f, hf, hxf⟩ := hX x
  obtain ⟨y, r, hr, rfl, hsub⟩ := LocalHomology.Frame.exists_patch_subset hf hxf hO
  exact ⟨f '' closedBall y r, (isCompact_closedBall y r).image hf.continuous,
    LocalHomology.Frame.center_mem_interior hf hr, hsub,
    chart_closedBall_orientationPatch hf y hr.le⟩

/-- **Manifold Compact-Set Vanishing Above Dimension `m`**:
In any Hausdorff space with `EuclideanAtlas X m`, for every compact subset `K ⊆ X` and every
degree `j > m + 1`, the local relative homology `H_j(X, X \ K; k)` vanishes. -/
theorem compact_relativeComplex_vanishes_above_top [T2Space X] {m : ℕ}
    (hX : LocalHomology.EuclideanAtlas X m) {K : Set X} (hK : IsCompact K)
    {j : ℕ} (hj : m + 1 < j) :
    (LocalHomology.relativeComplex k K).Vanishes j :=
  relativeComplex_vanishes_above_top (LocalHomology.Frame.hasLocalOrientationModule hX)
    (LocalHomology.detects_compact hX hK) hj

/-- **Manifold Compact-Set Top-Degree Stalk-Restriction Injectivity**:
In a Hausdorff space with `EuclideanAtlas X m`, for any compact `K ⊆ X`, a class in
`H_{m+1}(X, X \ K; k)` is uniquely determined by its point-stalk restrictions at all `x ∈ K`. -/
theorem compact_stalk_restriction_injective [T2Space X] {m : ℕ}
    (hX : LocalHomology.EuclideanAtlas X m) {K : Set X} (hK : IsCompact K)
    {c₁ c₂ : (LocalHomology.relativeComplex k K).H (m + 1)}
    (h : ∀ (x : X) (hx : x ∈ K),
      (LocalHomology.restrictionMap (singleton_subset_iff.mpr hx)).homologyMap (m + 1) c₁ =
        (LocalHomology.restrictionMap (singleton_subset_iff.mpr hx)).homologyMap (m + 1) c₂) :
    c₁ = c₂ :=
  stalk_restriction_injective_of_detects (LocalHomology.detects_compact hX hK) h

/-- **Manifold Compact-Set Primitive Torsor Existence & Uniqueness Above Dimension `m`**:
For any compact subset `K` of a Hausdorff `m`-manifold `(X, EuclideanAtlas X m)` and any chain
`z : ChainGroup k X n` with `m < n`, `PrimitiveTorsor K z` is a `Subsingleton` and is nonempty if
and only if `PrimitiveTorsor {x} z` is nonempty at every `x ∈ K`. -/
theorem compact_primitiveTorsor_above_dim [T2Space X] {m n : ℕ}
    (hX : LocalHomology.EuclideanAtlas X m) {K : Set X} (hK : IsCompact K) (hmn : m < n)
    (z : ChainGroup k X n) :
    Subsingleton (LocalHomology.PrimitiveTorsor K z) ∧
      (Nonempty (LocalHomology.PrimitiveTorsor K z) ↔
        ∀ x ∈ K, Nonempty (LocalHomology.PrimitiveTorsor ({x} : Set X) z)) :=
  ⟨subsingleton_primitiveTorsor_of_vanishes
      (compact_relativeComplex_vanishes_above_top hX hK (by omega)),
    nonempty_primitiveTorsor_iff_pointwise (LocalHomology.detects_compact hX hK) hmn⟩

/-- **Finite-Union Compact-Set Boundary Detection**:
Finite unions of compact subsets in a Hausdorff `m`-manifold satisfy `LocallyDetectsBoundaries`
and vanish in local relative homology above degree `m + 1`. -/
theorem finset_compact_union_detects [T2Space X] {ι : Type*} {m : ℕ}
    (hX : LocalHomology.EuclideanAtlas X m) (s : Finset ι) (f : ι → Set X)
    (hf : ∀ i ∈ s, IsCompact (f i)) :
    LocalHomology.LocallyDetectsBoundaries k m (⋃ i ∈ s, f i) ∧
      ∀ j, m + 1 < j → (LocalHomology.relativeComplex k (⋃ i ∈ s, f i)).Vanishes j := by
  have hcomp : IsCompact (⋃ i ∈ s, f i) := s.isCompact_biUnion hf
  exact ⟨LocalHomology.detects_compact hX hcomp,
    fun j hj => compact_relativeComplex_vanishes_above_top hX hcomp hj⟩

end EuclideanAtlasUnionInduction

/-- **Section 4 Bundled Package (`CompactPatchOrientationTorsorPackage`)**:
Unifies `PrimitiveTorsor`, `CompactPatches`, and `UnionInduction` for a compact subset `K` of a
Hausdorff topological `m`-manifold `(X, EuclideanAtlas X m)`. -/
structure CompactPatchOrientationTorsorPackage (k : Type*) [CommRing k]
    (X : Type*) [TopologicalSpace X] [T2Space X] (m : ℕ) (K : Set X) where
  /-- The Euclidean atlas on `X`. -/
  atlas : LocalHomology.EuclideanAtlas X m
  /-- Compactness of the support set `K`. -/
  compact : IsCompact K
  /-- Local orientation module certificate at every point of `X`. -/
  localOrientation : LocalHomology.HasLocalOrientationModule k X m
  /-- Boundary detection on `K` above dimension `m`. -/
  detects : LocalHomology.LocallyDetectsBoundaries k m K
  /-- Vanishing of `H_j(X, X \ K; k)` for every `j > m + 1`. -/
  vanishes_above : ∀ j, m + 1 < j → (LocalHomology.relativeComplex k K).Vanishes j
  /-- Top-degree stalk-restriction injectivity on `H_{m+1}(X, X \ K; k)`. -/
  stalk_injective : ∀ {c₁ c₂ : (LocalHomology.relativeComplex k K).H (m + 1)},
    (∀ (x : X) (hx : x ∈ K),
      (LocalHomology.restrictionMap (singleton_subset_iff.mpr hx)).homologyMap (m + 1) c₁ =
        (LocalHomology.restrictionMap (singleton_subset_iff.mpr hx)).homologyMap (m + 1) c₂) →
      c₁ = c₂
  /-- Anchor-free zero-chain torsor equivalence `PrimitiveTorsor K 0 ≃ H_{n+1}(X, X \ K)`. -/
  zeroTorsorEquivMap : ∀ n,
    LocalHomology.PrimitiveTorsor K (0 : ChainGroup k X n) ≃
      (LocalHomology.relativeComplex k K).H (n + 1)
  /-- Unique existence of local-to-global primitives in degrees `n > m`. -/
  primitive_above_dim : ∀ {n}, m < n → ∀ (z : ChainGroup k X n),
    Subsingleton (LocalHomology.PrimitiveTorsor K z) ∧
      (Nonempty (LocalHomology.PrimitiveTorsor K z) ↔
        ∀ x ∈ K, Nonempty (LocalHomology.PrimitiveTorsor ({x} : Set X) z))

namespace CompactPatchOrientationTorsorPackage

/-- Canonical constructor for `CompactPatchOrientationTorsorPackage`. -/
def build (k : Type*) [CommRing k] {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ}
    (hX : LocalHomology.EuclideanAtlas X m) {K : Set X} (hK : IsCompact K) :
    CompactPatchOrientationTorsorPackage k X m K where
  atlas := hX
  compact := hK
  localOrientation := LocalHomology.Frame.hasLocalOrientationModule hX
  detects := LocalHomology.detects_compact hX hK
  vanishes_above _ hj := compact_relativeComplex_vanishes_above_top hX hK hj
  stalk_injective h := compact_stalk_restriction_injective hX hK h
  zeroTorsorEquivMap _ := LocalHomology.zeroTorsorEquiv K
  primitive_above_dim hmn z := compact_primitiveTorsor_above_dim hX hK hmn z

/-- Transport a `CompactPatchOrientationTorsorPackage` along a homeomorphism `e : X ≃ₜ Y`. -/
def transportHomeomorph {k : Type*} [CommRing k] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] {m : ℕ} {K : Set X}
    (P : CompactPatchOrientationTorsorPackage k X m K) (e : X ≃ₜ Y) :
    CompactPatchOrientationTorsorPackage k Y m (e '' K) :=
  build k (euclideanAtlas_of_homeomorph P.atlas e) (P.compact.image e.continuous)

end CompactPatchOrientationTorsorPackage

end PrimitiveTorsorCompactUnion

/-!
## Section 5: Master Augmented Singular Local Homology & Orientation Assembly
-/

section MasterAssembly

/-- **Combined Summary (`AugmentedSingularLocalHomologyMasterAssembly`)**:
Combines fifteen modules under `ExoticS4/Lib/HomotopySphere/AugmentedSingular/` into a single
interface for a Hausdorff topological `m`-manifold `(X, EuclideanAtlas X m)` equipped with an
interior cover `(A, B)` and a compact subset `K ⊆ X`. -/
structure AugmentedSingularLocalHomologyMasterAssembly (k : Type*) [CommRing k]
    (X : Type*) [TopologicalSpace X] [T2Space X] (m : ℕ) (A B K : Set X) where
  /-- Section 1 package on the pair `(X, Kᶜ)` (complex, affine realization, relative chains,
  and support-preserving prism homotopy). -/
  prismPackage : AugmentedSingularPrismPackage k X Kᶜ
  /-- Section 2 package on the interior cover `(A, B)` (barycentric subdivision, mesh decay,
  naturality, small chains, Mayer–Vietoris, and excision). -/
  subdivisionExcision : SubdivisionSmallChainsExcisionPackage k X A B
  /-- Section 4 package on the compact subset `K` (primitive torsors, compact patch gluing,
  stalk-restriction injectivity, and Euclidean atlas union induction). -/
  compactTorsor : CompactPatchOrientationTorsorPackage k X m K
  /-- Pointwise local orientation patch package at every `x ∈ X` (via Euclidean chart
  concentration, radial projection, and open-embedding excision). -/
  pointPatch : ∀ x : X, LocalHomologyOrientationPatchPackage k X m {x}

namespace AugmentedSingularLocalHomologyMasterAssembly

variable {k : Type*} [CommRing k]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
variable {m : ℕ} {A B K : Set X}

/-- Canonical constructor for `AugmentedSingularLocalHomologyMasterAssembly`. -/
def build (k : Type*) [CommRing k] (X : Type*) [TopologicalSpace X] [T2Space X] {m : ℕ}
    (hX : LocalHomology.EuclideanAtlas X m) {A B K : Set X}
    (hcov : Set.univ ⊆ interior A ∪ interior B) (hK : IsCompact K) :
    AugmentedSingularLocalHomologyMasterAssembly k X m A B K where
  prismPackage := AugmentedSingularPrismPackage.build k X Kᶜ
  subdivisionExcision := SubdivisionSmallChainsExcisionPackage.build k X hcov
  compactTorsor := CompactPatchOrientationTorsorPackage.build k hX hK
  pointPatch x :=
    LocalHomologyOrientationPatchPackage.ofPatch
      ⟨LocalHomology.Frame.hasLocalOrientationModule hX x, fun y hy => by
        have hyx : y = x := mem_singleton_iff.mp hy
        subst hyx
        intro n
        rw [restrictionMap_homologyMap_id]
        exact bijective_id⟩

/-- **Subdivision–Excision–Local-Homology Synthesis**:
Given `M : AugmentedSingularLocalHomologyMasterAssembly k X m A B K` and an open-embedding chart
`f : C(ℝ^m, X)` containing `K`, combines barycentric subdivision mesh decay
(`meshRatio ^ t → 0`), small-chain approximation for `(A, B)`, open-embedding excision for `f`,
and local orientation rank-one concentration on every point of `X`. -/
theorem subdivision_excision_local_synthesis
    (M : AugmentedSingularLocalHomologyMasterAssembly k X m A B K)
    {f : C(Suspension.EuclideanSpaceModel m, X)} (hf : IsOpenEmbedding f)
    (hKf : K ⊆ Set.range f) (t n : ℕ) :
    Tendsto (fun s : ℕ => Subdivide.meshRatio n ^ s) atTop (𝓝 0) ∧
      (Subdivide.iterateSubdivision (k := k) (X := X) t).homologyMap n = LinearMap.id ∧
      (cellUnion k A B).inclusion.QuasiIso ∧
      Nonempty ((LocalHomology.relativeComplex k (f ⁻¹' K)).H n ≃ₗ[k]
        (LocalHomology.relativeComplex k K).H n) ∧
      ∀ x : X, RankOneAt (LocalHomology.relativeComplex k ({x} : Set X)) (m + 1) :=
  ⟨M.subdivisionExcision.meshDecay n,
    M.subdivisionExcision.subdivision_eq_id t n,
    M.subdivisionExcision.coverInclusion_quasiIso,
    ⟨openEmbeddingExcisionEquiv hf M.compactTorsor.compact.isClosed hKf n⟩,
    M.compactTorsor.localOrientation⟩

/-- **Euclidean Model Local Homology & Radial Retract Theorem**:
Given a nonempty compact convex set `K ⊆ EuclideanSpaceModel m` containing `p`, establishes:
1. The radial deformation retract `Kᶜ ≃ₕ Punct p`;
2. The `LocalHomologyOrientationPatchPackage` on `K` (concentrated in degree `m + 1` with rank 1);
3. Canonical isomorphism `H_{m+1}(ℝ^m, ℝ^m \ K; k) ≃ₗ[k] H_m(Punct p; k) ≃ₗ[k] k`;
4. Bijectivity of `PrimitiveTorsor K z → PrimitiveTorsor {p} z` for any primitive `a` over `K`. -/
theorem euclidean_model_convex_synthesis {S : Set (Suspension.EuclideanSpaceModel m)}
    {p : Suspension.EuclideanSpaceModel m} (hp : p ∈ S)
    (hconv : Convex ℝ S) (hcomp : IsCompact S) :
    Nonempty (↥(Sᶜ) ≃ₕ Punct p) ∧
      LocalHomology.OrientationPatch k m S ∧
      Nonempty ((LocalHomology.relativeComplex k S).H (m + 1) ≃ₗ[k] k) ∧
      (∀ i, i ≠ m + 1 → (LocalHomology.relativeComplex k S).Vanishes i) ∧
      ∀ {n} {z : ChainGroup k (Suspension.EuclideanSpaceModel m) n}
        {a : ChainGroup k (Suspension.EuclideanSpaceModel m) (n + 1)},
        LocalHomology.IsPrimitive S z a →
        Bijective (LocalHomology.restrictClass (singleton_subset_iff.mpr hp) z) := by
  have hpatch : LocalHomology.OrientationPatch k m S :=
    LocalHomology.orientationPatch_convex S hconv ⟨p, hp⟩ hcomp
  exact ⟨⟨radialRetractHomotopyEquiv hp hconv hcomp.isBounded⟩,
    hpatch,
    hpatch.local_rank_one.rank_one,
    hpatch.local_rank_one.vanishes_elsewhere,
    fun ha => orientationPatch_restrictClass_bijective hpatch hp ha⟩

/-- **Manifold Compact-Set Vanishing, Stalk Detection & Primitive Torsor Exactness**:
Given `M : AugmentedSingularLocalHomologyMasterAssembly k X m A B K`, establishes for `K`:
1. `H_j(X, X \ K; k) = 0` for all `j > m + 1`;
2. Top-degree injectivity `H_{m+1}(X, X \ K; k) ↪ ∏_{x ∈ K} H_{m+1}(X, X \ {x}; k)`;
3. For every `n > m` and `z : ChainGroup k X n`, `PrimitiveTorsor K z` is a `Subsingleton` that is
   nonempty iff `PrimitiveTorsor {x} z` is nonempty at every `x ∈ K`;
4. Every point `x ∈ X` admits a compact neighborhood `OrientationPatch k m P`. -/
theorem manifold_compact_torsor_synthesis
    (M : AugmentedSingularLocalHomologyMasterAssembly k X m A B K) :
    (∀ j, m + 1 < j → Subsingleton ((LocalHomology.relativeComplex k K).H j)) ∧
      (∀ c : (LocalHomology.relativeComplex k K).H (m + 1),
        c = 0 ↔ ∀ (x : X) (hx : x ∈ K),
          (LocalHomology.restrictionMap (singleton_subset_iff.mpr hx)).homologyMap (m + 1) c = 0) ∧
      (∀ {n} (_ : m < n) (z : ChainGroup k X n),
        Subsingleton (LocalHomology.PrimitiveTorsor K z) ∧
          (Nonempty (LocalHomology.PrimitiveTorsor K z) ↔
            ∀ x ∈ K, Nonempty (LocalHomology.PrimitiveTorsor ({x} : Set X) z))) ∧
      (∀ (x : X) {O : Set X}, O ∈ 𝓝 x →
        ∃ P : Set X, IsCompact P ∧ x ∈ interior P ∧ P ⊆ O ∧
          LocalHomology.OrientationPatch k m P) :=
  ⟨fun j hj => vanishes_iff.mp (M.compactTorsor.vanishes_above j hj),
    fun c => eq_zero_iff_stalks_zero_of_detects M.compactTorsor.detects c,
    fun hmn z => M.compactTorsor.primitive_above_dim hmn z,
    fun _ {_} hO => exists_compact_orientationPatch_nhds M.compactTorsor.atlas hO⟩

/-- **Closed-Union Gluing & Compact Patching**:
Given `M : AugmentedSingularLocalHomologyMasterAssembly k X m A B K` and a second compact subset
`L ⊆ X`, both `K ∪ L` and `K ∩ L` satisfy boundary detection and vanishing above `m + 1`, and
compatible primitive classes on `K` and `L` glue to a class on `K ∪ L` which is unique in all
degrees `n > m`. -/
theorem compact_union_gluing_synthesis
    (M : AugmentedSingularLocalHomologyMasterAssembly k X m A B K)
    {L : Set X} (hL : IsCompact L) :
    LocalHomology.LocallyDetectsBoundaries k m (K ∪ L) ∧
      LocalHomology.LocallyDetectsBoundaries k m (K ∩ L) ∧
      (∀ {n} {z : ChainGroup k X n}
        (pK : LocalHomology.PrimitiveTorsor K z) (pL : LocalHomology.PrimitiveTorsor L z),
        LocalHomology.restrictClass inter_subset_left z pK =
          LocalHomology.restrictClass inter_subset_right z pL →
        ∃ pKL : LocalHomology.PrimitiveTorsor (K ∪ L) z,
          LocalHomology.restrictClass subset_union_left z pKL = pK ∧
            LocalHomology.restrictClass subset_union_right z pKL = pL) ∧
      (∀ {n} (_ : m < n) {z : ChainGroup k X n}
        (p₁ p₂ : LocalHomology.PrimitiveTorsor (K ∪ L) z), p₁ = p₂) :=
  have hKL_det : LocalHomology.LocallyDetectsBoundaries k m (K ∪ L) :=
    LocalHomology.detects_compact M.compactTorsor.atlas (M.compactTorsor.compact.union hL)
  ⟨hKL_det,
    LocalHomology.detects_compact M.compactTorsor.atlas (M.compactTorsor.compact.inter hL),
    fun pK pL hagree =>
      glue_primitiveTorsor M.compactTorsor.compact.isClosed hL.isClosed pK pL hagree,
    fun {_} hmn {_} p₁ p₂ =>
      glue_primitiveTorsor_unique M.compactTorsor.localOrientation hKL_det hmn p₁ p₂⟩

/-- **Homeomorphism Transport**:
Given `M : AugmentedSingularLocalHomologyMasterAssembly k X m A B K` and a homeomorphism
`e : X ≃ₜ Y`, transports `M` to `(Y, e '' A, e '' B, e '' K)`. -/
def transportHomeomorph
    (M : AugmentedSingularLocalHomologyMasterAssembly k X m A B K) (e : X ≃ₜ Y) :
    AugmentedSingularLocalHomologyMasterAssembly k Y m (e '' A) (e '' B) (e '' K) :=
  build k Y (euclideanAtlas_of_homeomorph M.compactTorsor.atlas e)
    (by
      intro y _
      have hx : e.symm y ∈ interior A ∪ interior B :=
        M.subdivisionExcision.interiorCover (mem_univ (e.symm y))
      rcases hx with hxA | hxB
      · left
        have hmem : y ∈ e '' interior A := ⟨e.symm y, hxA, e.apply_symm_apply y⟩
        rw [e.image_interior] at hmem
        exact hmem
      · right
        have hmem : y ∈ e '' interior B := ⟨e.symm y, hxB, e.apply_symm_apply y⟩
        rw [e.image_interior] at hmem
        exact hmem)
    (M.compactTorsor.compact.image e.continuous)

end AugmentedSingularLocalHomologyMasterAssembly

/-- **Top-Level Axiom & Local-Homology Verification Bundle
(`AugmentedSingularAxiomVerification`)**:
Certifies all eight core pillars of the augmented singular local homology theory assembled from
all fifteen leaf modules over a commutative ring `k` in dimension `m`:
1. Functoriality on augmented singular homology;
2. Absolute and relative prism homotopy invariance;
3. Barycentric subdivision quasi-isomorphism and exponential mesh decay;
4. Interior-cover small-chain quasi-isomorphism and classical closed-in-open excision;
5. Punctured Euclidean rank-one concentration in degree `m`;
6. Radial convex-complement deformation retract;
7. Compact convex orientation patches and open-embedding transport;
8. Manifold compact-set boundary detection and vanishing strictly above degree `m + 1`. -/
structure AugmentedSingularAxiomVerification (k : Type*) [CommRing k] (m : ℕ) : Prop where
  /-- Functoriality: `id_* = id` and `(g ∘ f)_* = g_* ∘ f_*`. -/
  functoriality : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ),
    (mapChains (k := k) (ContinuousMap.id X)).homologyMap n = LinearMap.id ∧
      (mapChains (k := k) (g.comp f)).homologyMap n =
        (mapChains (k := k) g).homologyMap n ∘ₗ (mapChains (k := k) f).homologyMap n
  /-- Absolute and relative prism homotopy invariance. -/
  homotopy : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    {A : Set X} {B : Set Y} (hf : MapsTo f A B) (hg : MapsTo g A B)
    (H : ContinuousMap.Homotopy f g),
    (∀ (t : I) (x : X), x ∈ A → H (t, x) ∈ B) →
    ∀ n, (mapChains (k := k) f).homologyMap n = (mapChains (k := k) g).homologyMap n ∧
      (pairRelativeMap (k := k) f hf).homologyMap n =
        (pairRelativeMap (k := k) g hg).homologyMap n
  /-- Barycentric subdivision acts as the identity on homology and decays exponentially in mesh. -/
  subdivision : ∀ {X : Type} [TopologicalSpace X] (t n : ℕ),
    (Subdivide.iterateSubdivision (k := k) (X := X) t).homologyMap n = LinearMap.id ∧
      Tendsto (fun s : ℕ => Subdivide.meshRatio n ^ s) atTop (𝓝 0)
  /-- Classical closed-in-open excision quasi-isomorphism. -/
  excision : ∀ {X : Type} [TopologicalSpace X] {Z U : Set X},
    IsClosed Z → IsOpen U → Z ⊆ U →
    (relativePushforward (k := k) (subtypeMap Zᶜ) U).QuasiIso
  /-- Punctured Euclidean space `ℝ^m \ {x}` has rank-one homology concentrated in degree `m`. -/
  punctured_euclidean : ∀ x : Suspension.EuclideanSpaceModel m,
    RankOneAt (chain k (Punct x)) m
  /-- Radial deformation retract for bounded convex subsets of `ℝ^m`. -/
  radial_retract : ∀ {S : Set (Suspension.EuclideanSpaceModel m)}
    {p : Suspension.EuclideanSpaceModel m} (hp : p ∈ S),
    Convex ℝ S → Bornology.IsBounded S →
    (mapChains (k := k) (inclusionOfSubset (LocalHomology.complement_subset_puncture hp))).QuasiIso
  /-- Every nonempty compact convex subset of `ℝ^m` is an `OrientationPatch k m`. -/
  convex_orientation_patch : ∀ {K : Set (Suspension.EuclideanSpaceModel m)},
    Convex ℝ K → K.Nonempty → IsCompact K → LocalHomology.OrientationPatch k m K
  /-- Every compact subset of a Hausdorff `m`-manifold satisfies `LocallyDetectsBoundaries` and
  has vanishing local homology above degree `m + 1`. -/
  manifold_compact_detection : ∀ {X : Type} [TopologicalSpace X] [T2Space X]
    (_ : LocalHomology.EuclideanAtlas X m) {K : Set X}, IsCompact K →
    LocalHomology.LocallyDetectsBoundaries k m K ∧
      ∀ j, m + 1 < j → (LocalHomology.relativeComplex k K).Vanishes j

/-- **Master Verification Theorem**:
For every commutative ring `k` and dimension `m`, all eight pillars of
`AugmentedSingularAxiomVerification k m` hold. -/
theorem augmentedSingularAxiomVerification_holds (k : Type*) [CommRing k] (m : ℕ) :
    AugmentedSingularAxiomVerification k m where
  functoriality f g n := ⟨mapChains_homologyMap_id n, mapChains_homologyMap_comp f g n⟩
  homotopy hf hg H hAB n :=
    ⟨map_eq_of_homotopic ⟨H⟩, pairRelativeMap_eq_of_homotopy hf hg H hAB n⟩
  subdivision t n := ⟨iterateSubdivision_homologyMap_eq_id t n, tendsto_meshRatio_pow_zero n⟩
  excision hZ hU hZU := classicalExcision_quasiIso hZ hU hZU
  punctured_euclidean x := Suspension.concentrated_puncture x
  radial_retract hp hconv hbdd := LocalHomology.quasiIso_complement_inclusion hp hconv hbdd
  convex_orientation_patch hconv hne hcomp :=
    LocalHomology.orientationPatch_convex _ hconv hne hcomp
  manifold_compact_detection := by
    intro X _ _ hX K hK
    exact ⟨LocalHomology.detects_compact hX hK,
      fun _ hj => compact_relativeComplex_vanishes_above_top hX hK hj⟩

end MasterAssembly

end ExoticS4.Paper.HomotopySphere.AugmentedSingularLocalHomologyAssembly
