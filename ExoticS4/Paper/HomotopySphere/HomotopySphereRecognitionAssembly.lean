/-
Topological homotopy four-sphere recognition assembly bridging all fourteen leaves of
`ExoticS4/Lib/HomotopySphere/`: local orientations, top-degree duality, Euler open-cover
calculus, manifold finiteness, punctured-manifold acyclicity, polyhedral nerve contraction,
ball-chart exterior collapse, Euler-two recognition, and Mathlib singular homology equivalence.
-/
module

public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.EulerOpenCover
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.FourManifold
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.LocalOrientations
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.TopDegree
public import ExoticS4.Lib.HomotopySphere.Finiteness
public import ExoticS4.Lib.HomotopySphere.HomotopySphere.AcyclicPuncture
public import ExoticS4.Lib.HomotopySphere.HomotopySphere.Collapse
public import ExoticS4.Lib.HomotopySphere.HomotopySphere.Contraction
public import ExoticS4.Lib.HomotopySphere.HomotopySphere.PolyhedralExtension
public import ExoticS4.Lib.HomotopySphere.HomotopySphere.PuncturedManifold
public import ExoticS4.Lib.HomotopySphere.HomotopySphere.Recognition
public import ExoticS4.Lib.HomotopySphere.Main
public import ExoticS4.Lib.HomotopySphere.MathlibComparison
public import ExoticS4.Lib.HomotopySphere.MathlibRecognition

/-!
# Homotopy four-sphere recognition assembly

This module assembles and unifies the fourteen leaf modules of `ExoticS4/Lib/HomotopySphere/`
supporting the topological recognition step (`T.1`–`T.5`, Proposition 2.3 of Paper X) consumed
by `ExoticS4/Main.lean`:

1. **Local orientations, top-degree duality & Euler-two integral homology spheres**
   (`LocalOrientations`, `TopDegree`, `EulerOpenCover`, `Finiteness`, `FourManifold`):
   packages pointwise primitive-torsor trivializations (`LocalOrientationPackage`), top-degree
   duality and coherent stalk-to-stalk orientation transport (`TopDegreeDualityPackage`),
   rational-from-integral vanishing (`rational_vanishing_of_integral`), Mayer–Vietoris open-cover
   Euler arithmetic, unique Euler characteristics of compact smooth manifolds, the exact
   four-manifold Betti formula `χ(X) = 2 + b₂(X)`, and `IntegralHomologySpherePackage`.
2. **Punctured four-manifold acyclicity & polyhedral contraction/collapse**
   (`PuncturedManifold`, `AcyclicPuncture`, `PolyhedralExtension`, `Contraction`, `Collapse`):
   packages compact neighborhood ANE extensions (`CompactNeighborhoodExtension`), finite nerve
   approximations (`NerveApproximation`), null-homotopy transfer through acyclic locally
   Euclidean targets, and the chart-ball puncture/exterior collapse package
   (`PunctureCollapsePackage`) including exterior contractibility and homotopy extension.
3. **Euler-characteristic homotopy four-sphere recognition** (`Recognition`, `Main`):
   computes `HasEulerCharacteristic k S⁴ 2` directly from a stereographic two-chart open cover
   and `PuncturedEuclidean`, packages the exterior collapse quotient map
   (`CollapseRecognitionPackage`), and provides the one-stop recognition package
   (`EulerRecognitionPackage`) with exact bidirectional equivalences to `X ≃ₕ S⁴`.
4. **Mathlib singular homology comparison & recognition bridge** (`MathlibComparison`,
   `MathlibRecognition`): packages chain-level and homology-level identifications
   (`MathlibChainComparisonPackage`), establishes the exact equivalence between
   `AugmentedSingular.HasEulerCharacteristic ℚ X e` and the Mathlib alternating Betti sum
   `mathlibEulerChar4 X = e` (`hasEulerCharacteristic_iff_mathlibEulerChar4`), and bundles
   the complete Mathlib singular homology profile (`MathlibHomologySphereProfile`).
5. **Master unifying assembly**: combines all four packages into
   `RecognitionAssembly`, provides uniform constructors from every equivalent
   input hypothesis, and proves the eight-way equivalence `homotopy_four_sphere_tfae` (together
   with its finiteness-free smooth refinement `smooth_homotopy_four_sphere_tfae` and homotopy
   invariance transport).
-/

@[expose] public noncomputable section

namespace ExoticS4.Paper.HomotopySphere.HomotopySphereRecognitionAssembly

open CategoryTheory AlgebraicTopology Simplicial Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval
open OAI OAI.AlgebraicTopology
open OAI.AlgebraicTopology.AugmentedSingular
open OAI.AlgebraicTopology.AugmentedSingular.LocalHomology
open OAI.AlgebraicTopology.AugmentedSingular.FourManifold
open OAI.AlgebraicTopology.HomotopySphere
open ExoticS4.HomotopySphere

/-- The model unit four-sphere `S⁴ ⊂ ℝ⁵` used throughout the recognition chain. -/
abbrev S4 : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

/-!
## Section 1: Local Orientations, Top-Degree Duality & Euler-Two Homology Spheres
-/

section LocalOrientationAndDuality

/-- Bundled local orientation data on an `m`-dimensional topological manifold over a ring `k`,
assembling `EuclideanAtlas`, local `OrientationPatch`es, primitive-torsor trivializations
(`primitiveEquiv`), stalk bijectivity (`bijective_toStalk`), and open germ agreement. -/
structure LocalOrientationPackage (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]
    [T2Space X] (m : ℕ) : Prop where
  /-- The underlying Euclidean atlas of open embeddings `ℝᵐ ↪ X`. -/
  atlas : EuclideanAtlas X m

namespace LocalOrientationPackage

variable {k : Type} [CommRing k] {X : Type} [TopologicalSpace X] [T2Space X] {m : ℕ}

/-- Build a `LocalOrientationPackage` directly from a `EuclideanAtlas`. -/
theorem ofAtlas (P : EuclideanAtlas X m) : LocalOrientationPackage k X m :=
  ⟨P⟩

/-- Build a `LocalOrientationPackage` from a boundaryless `ChartedSpace` modeled on a
finite-dimensional real normed space of dimension `m`. -/
theorem ofChartedSpace {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (M : ModelWithCorners ℝ E H) [M.Boundaryless]
    [ChartedSpace H X] (hdim : Module.finrank ℝ E = m) :
    LocalOrientationPackage k X m :=
  ⟨atlas_of_chartedSpace M hdim⟩

/-- The canonical four-dimensional `LocalOrientationPackage` on a `ChartedSpace` over `ℝ⁴`. -/
theorem ofFourManifold [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] :
    LocalOrientationPackage k X 4 :=
  ⟨euclideanAtlas⟩

variable (L : LocalOrientationPackage k X m)

/-- The closed chart patch around `x : X` carries a canonical `OrientationPatch`. -/
theorem patch (x : X) : OrientationPatch k m (L.atlas.closedPatch x) :=
  L.atlas.orientationPatch x

/-- The primitive-torsor trivialization `k ≃ PrimitiveTorsor (closedPatch x) z` for any
`m`-cycle `z`. -/
def primitiveEquiv (x : X) {z : ChainGroup k X m} (hz : (chain k X).Cycle z) :
    k ≃ PrimitiveTorsor (L.atlas.closedPatch x) z :=
  (L.patch x).primitiveEquiv hz

/-- Restriction from a closed chart patch to any point stalk inside it is bijective. -/
theorem bijective_toStalk (x : X) {y : X} (hy : y ∈ L.atlas.closedPatch x)
    {z : ChainGroup k X m} (hz : (chain k X).Cycle z) :
    Bijective (toLocalHomology (z := z) hy) :=
  (L.patch x).bijective_toStalk hz hy

/-- Pointwise stalk trivialization `k ≃ PrimitiveTorsor {y} z` induced by a chart around `x`
containing `y` in its closed patch. -/
def stalkEquiv (x : X) {y : X} (hy : y ∈ L.atlas.closedPatch x)
    {z : ChainGroup k X m} (hz : (chain k X).Cycle z) :
    k ≃ PrimitiveTorsor {y} z :=
  (L.primitiveEquiv x hz).trans (Equiv.ofBijective _ (L.bijective_toStalk x hy hz))

/-- On points `y` in the open patch around `x`, `stalkEquiv` agrees definitionally with the
branch of `EuclideanAtlas.sectionGerms`. -/
theorem stalkEquiv_openPatch_eq_branch (x : X) (y : L.atlas.openPatch x)
    {z : ChainGroup k X m} (hz : (chain k X).Cycle z) (a : k) :
    L.stalkEquiv x (L.atlas.patch_subset x y.property) hz a =
      (L.atlas.sectionGerms z hz).branch x y a :=
  rfl

/-- Agreement of two patch primitives on the overlap of two open patches is an open locus. -/
theorem isOpen_stalkAgreement (x₁ x₂ : X) {z : ChainGroup k X m}
    (a₁ : PrimitiveTorsor (L.atlas.closedPatch x₁) z)
    (a₂ : PrimitiveTorsor (L.atlas.closedPatch x₂) z) :
    IsOpen ({y | ∃ (h₁ : y ∈ L.atlas.openPatch x₁) (h₂ : y ∈ L.atlas.openPatch x₂),
      toLocalHomology (L.atlas.patch_subset x₁ h₁) a₁ =
        toLocalHomology (L.atlas.patch_subset x₂ h₂) a₂} : Set X) :=
  open_agreement (L.atlas.isOpen_patch x₁) (L.atlas.isOpen_patch x₂) a₁ a₂

/-- On a compact manifold, any pointwise family of primitive germs locally representable on each
open chart patch glues to a single global primitive on `Set.univ`. -/
theorem represented_globally [CompactSpace X] {z : ChainGroup k X m}
    (u : ∀ x : X, PrimitiveTorsor {x} z)
    (hlocal : ∀ x : X, LocalHomology.Section.RepresentableOn u (L.atlas.openPatch x)) :
    LocalHomology.Section.RepresentableOn u Set.univ :=
  LocalHomology.Section.represented_globally u L.atlas hlocal

include L in
/-- On a compact simply connected manifold, any stalk value `w : PrimitiveTorsor {b} z` at a
single basepoint extends to a global primitive over `Set.univ`. -/
theorem extends_stalk [CompactSpace X] [SimplyConnectedSpace X] {z : ChainGroup k X m}
    (hz : (chain k X).Cycle z) (b : X) (w : PrimitiveTorsor {b} z) :
    ∃ a : PrimitiveTorsor Set.univ z, toLocalHomology (Set.mem_univ b) a = w :=
  LocalHomology.extends_stalk L.atlas hz b w

end LocalOrientationPackage

/-- Top-degree duality package for a closed simply connected `m`-manifold (`0 < m`) over `k`:
bundles vanishing above `m`, vanishing in degree `m - 1`, rank-one top homology, and pointwise
local-orientation and top-restriction isomorphisms. -/
structure TopDegreeDualityPackage (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]
    (m : ℕ) : Prop where
  /-- Augmented singular homology vanishes strictly above degree `m + 1`. -/
  vanishes_above : ∀ n : ℕ, m + 1 < n → (chain k X).Vanishes n
  /-- Augmented singular homology vanishes in slot `m` (ordinary degree `m - 1`). -/
  vanishes_below_top : (chain k X).Vanishes m
  /-- Top augmented homology (ordinary degree `m`) is free of rank one over `k`. -/
  top_rank_one : Nonempty (augmentedHomology k X (m + 1) ≃ₗ[k] k)
  /-- For every point `x : X`, the local orientation map `H_m(X; k) → H_m(X, X \ {x}; k)` is
  bijective. -/
  bijective_orientation :
    ∀ x : X, Bijective ((awayFrom k {x}).quotientMap.homologyMap (m + 1))
  /-- For every point `x : X`, the top restriction map `H_m(X, ∅; k) → H_m(X, X \ {x}; k)` is
  bijective. -/
  bijective_restriction :
    ∀ x : X, Bijective ((restrictionMap (k := k) (subset_univ {x})).homologyMap (m + 1))

namespace TopDegreeDualityPackage

variable {k : Type} [CommRing k] {X : Type} [TopologicalSpace X] {m : ℕ}

/-- Construct `TopDegreeDualityPackage` from a `EuclideanAtlas` on a compact Hausdorff simply
connected manifold of positive dimension `m`. -/
theorem ofAtlas [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
    (P : EuclideanAtlas X m) (hm : 0 < m) : TopDegreeDualityPackage k X m where
  vanishes_above _ hn := vanishes_above_dimension P hn
  vanishes_below_top := vanishes_below_top_degree P hm
  top_rank_one := top_homology_rank_one P hm
  bijective_orientation := bijective_orientation_map P hm
  bijective_restriction := bijective_top_restriction P

/-- Construct `TopDegreeDualityPackage` from a `LocalOrientationPackage`. -/
theorem ofLocalOrientation [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
    (L : LocalOrientationPackage k X m) (hm : 0 < m) : TopDegreeDualityPackage k X m :=
  ofAtlas L.atlas hm

/-- Construct `TopDegreeDualityPackage` from a boundaryless `ChartedSpace` of dimension `m > 0`. -/
theorem ofChartedSpace [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (M : ModelWithCorners ℝ E H) [M.Boundaryless] [ChartedSpace H X]
    (hdim : Module.finrank ℝ E = m) (hm : 0 < m) :
    TopDegreeDualityPackage k X m :=
  ofAtlas (atlas_of_chartedSpace M hdim) hm

/-- The canonical four-dimensional `TopDegreeDualityPackage` on a closed simply connected
topological four-manifold. -/
theorem ofFourManifold [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [CompactSpace X]
    [T2Space X] [SimplyConnectedSpace X] : TopDegreeDualityPackage k X 4 :=
  ofAtlas euclideanAtlas (by omega)

variable (D : TopDegreeDualityPackage k X m)

/-- The canonical linear isomorphism `H_m(X; k) ≃ₗ[k] H_m(X, X \ {x}; k)` at a point `x : X`. -/
def orientationEquiv (x : X) :
    augmentedHomology k X (m + 1) ≃ₗ[k] (relativeComplex k {x}).H (m + 1) :=
  LinearEquiv.ofBijective ((awayFrom k {x}).quotientMap.homologyMap (m + 1))
    (D.bijective_orientation x)

/-- Canonical stalk-to-stalk orientation transport
`H_m(X, X \ {x}; k) ≃ₗ[k] H_m(X, X \ {y}; k)` mediated by the global top homology `H_m(X; k)`. -/
def stalkComparisonEquiv (x y : X) :
    (relativeComplex k {x}).H (m + 1) ≃ₗ[k] (relativeComplex k {y}).H (m + 1) :=
  (D.orientationEquiv x).symm.trans (D.orientationEquiv y)

/-- Orientation transport from `x` to `x` is the identity equivalence. -/
theorem stalkComparisonEquiv_self (x : X) :
    D.stalkComparisonEquiv x x = LinearEquiv.refl k _ := by
  ext v
  simp [stalkComparisonEquiv]

/-- Orientation transport is coherent under composition `x → y → z`. -/
theorem stalkComparisonEquiv_trans (x y z : X) :
    (D.stalkComparisonEquiv x y).trans (D.stalkComparisonEquiv y z) =
      D.stalkComparisonEquiv x z := by
  ext v
  simp [stalkComparisonEquiv]

/-- Inverting orientation transport from `x` to `y` gives transport from `y` to `x`. -/
theorem stalkComparisonEquiv_symm (x y : X) :
    (D.stalkComparisonEquiv x y).symm = D.stalkComparisonEquiv y x := by
  ext v
  simp [stalkComparisonEquiv]

include D in
/-- A global top-degree homology class vanishes if and only if its restriction to a single
point stalk `x` vanishes. -/
theorem top_eq_zero_iff_stalk_eq_zero (x : X) (α : augmentedHomology k X (m + 1)) :
    α = 0 ↔ (awayFrom k {x}).quotientMap.homologyMap (m + 1) α = 0 :=
  ((D.orientationEquiv x).map_eq_zero_iff).symm

include D in
/-- Two global top-degree homology classes agree if and only if they agree at a single stalk. -/
theorem top_eq_iff_stalk_eq (x : X) (α β : augmentedHomology k X (m + 1)) :
    α = β ↔
      (awayFrom k {x}).quotientMap.homologyMap (m + 1) α =
        (awayFrom k {x}).quotientMap.homologyMap (m + 1) β :=
  (D.orientationEquiv x).injective.eq_iff.symm

include D in
/-- Ordinary singular homology vanishes strictly above the manifold dimension `m`. -/
theorem vanishes_ordinary_above {i : ℕ} (hi : m < i) :
    Subsingleton (AugmentedSingular.homology k X i) := by
  cases i with
  | zero => omega
  | succ j =>
    exact AugmentedComplex.vanishes_iff.mp (D.vanishes_above (j + 2) (by omega))

include D in
/-- For `1 < m`, ordinary singular homology vanishes in degree `m - 1`. -/
theorem vanishes_ordinary_below_top (hm : 1 < m) :
    Subsingleton (AugmentedSingular.homology k X (m - 1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  exact AugmentedComplex.vanishes_iff.mp D.vanishes_below_top

/-- In degree `m + 1` (for `0 < m`), the relative-to-empty map is bijective on homology. -/
theorem bijective_relativeToEmpty_top (hm : 0 < m) :
    Bijective ((relativeToEmpty (k := k) X).homologyMap (m + 1)) :=
  LocalHomology.bijective_relativeToEmpty (k := k) (X := X) (by omega)

end TopDegreeDualityPackage

/-! ### Coefficient Change, Euler Open-Cover Arithmetic & Manifold Finiteness -/

/-- For any `FaceSystem`, vanishing of integral homology in slot `n` implies vanishing of
rational homology in slot `n` (clearing denominators via `FaceSystem.clear_denominators`). -/
theorem rational_vanishing_of_integral (A : FaceSystem.{0}) {n : ℕ}
    (hZ : (A.chain ℤ).Vanishes n) : (A.chain ℚ).Vanishes n := by
  intro x hx
  obtain ⟨r, hr, z, hz⟩ := FaceSystem.clear_denominators x
  have hrcast : (r : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  have hz_cycle : (A.chain ℤ).Cycle z := by
    cases n with
    | zero => exact AugmentedComplex.Cycle.degree_zero (A := A.chain ℤ) z
    | succ m =>
      apply (AugmentedComplex.Cycle.iff_d_eq_zero _).mpr
      apply FaceSystem.rationalize_injective A (n := m)
      have hcomm :
          FaceSystem.rationalize (A.C m) ((A.chain ℤ).d z) =
            (A.chain ℚ).d (FaceSystem.rationalize (A.C (m + 1)) z) :=
        (FaceSystem.changeCoefficients_comm A (Int.castRingHom ℚ) z).symm
      rw [hcomm, ← hz, map_smul, (AugmentedComplex.Cycle.iff_d_eq_zero _).mp hx, smul_zero,
        map_zero]
  obtain ⟨y, hy⟩ := hZ z hz_cycle
  refine ⟨(r : ℚ)⁻¹ • FaceSystem.rationalize (A.C (n + 1)) y, ?_⟩
  have hcomm :
      (A.chain ℚ).d (FaceSystem.rationalize (A.C (n + 1)) y) =
        FaceSystem.rationalize (A.C n) ((A.chain ℤ).d y) :=
    FaceSystem.changeCoefficients_comm A (Int.castRingHom ℚ) y
  rw [map_smul, hcomm, hy, ← hz, inv_smul_smul₀ hrcast]

/-- The Euler characteristic of a topological space, when it exists, is unique. -/
theorem hasEulerCharacteristic_unique {k : Type} [Field k] {X : Type} [TopologicalSpace X]
    {a b : ℤ} (ha : HasEulerCharacteristic k X a) (hb : HasEulerCharacteristic k X b) :
    a = b := by
  have h := AugmentedComplex.HasEulerCharacteristic.unique ha hb
  omega

/-- Existence of a prescribed Euler characteristic is invariant under homotopy equivalence. -/
theorem hasEulerCharacteristic_iff_homotopyEquiv {k : Type} [Field k]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap.HomotopyEquiv X Y) (e : ℤ) :
    HasEulerCharacteristic k X e ↔ HasEulerCharacteristic k Y e :=
  ⟨HasEulerCharacteristic.homotopyEquiv f, HasEulerCharacteristic.homotopyEquiv f.symm⟩

/-- Existence of a prescribed Euler characteristic is invariant under homeomorphism. -/
theorem hasEulerCharacteristic_iff_homeomorph {k : Type} [Field k]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) (e : ℤ) :
    HasEulerCharacteristic k X e ↔ HasEulerCharacteristic k Y e :=
  hasEulerCharacteristic_iff_homotopyEquiv f.toHomotopyEquiv e

/-- Open-cover Mayer–Vietoris formula for two open subsets covering `X`. -/
theorem hasEulerCharacteristic_of_isOpen_cover {k : Type} [Field k]
    {X : Type} [TopologicalSpace X] {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hcov : A ∪ B = Set.univ)
    {a b c : ℤ} (ea : HasEulerCharacteristic k A a) (eb : HasEulerCharacteristic k B b)
    (ec : HasEulerCharacteristic k ↥(A ∩ B) c) :
    HasEulerCharacteristic k X (a + b - c) := by
  refine HasEulerCharacteristic.open_cover (A := A) (B := B) ?_ ea eb ec
  rw [hA.interior_eq, hB.interior_eq, hcov]

/-- Recovering the Euler characteristic of one open piece from an open cover of `X`. -/
theorem hasEulerCharacteristic_left_of_isOpen_cover {k : Type} [Field k]
    {X : Type} [TopologicalSpace X] {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hcov : A ∪ B = Set.univ)
    {b c e : ℤ} (eb : HasEulerCharacteristic k B b) (ec : HasEulerCharacteristic k ↥(A ∩ B) c)
    (ex : HasEulerCharacteristic k X e) :
    HasEulerCharacteristic k A (e + c - b) := by
  refine HasEulerCharacteristic.left_of_cover (A := A) (B := B) ?_ eb ec ex
  rw [hA.interior_eq, hB.interior_eq, hcov]

/-- Recovering the Euler characteristic of the overlap from an open cover of `X`. -/
theorem hasEulerCharacteristic_inter_of_isOpen_cover {k : Type} [Field k]
    {X : Type} [TopologicalSpace X] {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hcov : A ∪ B = Set.univ)
    {a b e : ℤ} (ea : HasEulerCharacteristic k A a) (eb : HasEulerCharacteristic k B b)
    (ex : HasEulerCharacteristic k X e) :
    HasEulerCharacteristic k ↥(A ∩ B) (a + b - e) := by
  refine HasEulerCharacteristic.intersection_of_cover (A := A) (B := B) ?_ ea eb ex
  rw [hA.interior_eq, hB.interior_eq, hcov]

/-- Exact Mayer–Vietoris union formula for two open subsets `U₁, U₂ ⊆ V`, tracking the value
`a + b - c` explicitly (refining `ExoticS4.HomotopySphere.exists_euler_union`). -/
theorem hasEulerCharacteristic_union_open {k : Type} [Field k]
    {V : Type} [TopologicalSpace V] {U₁ U₂ : Set V}
    (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) {a b c : ℤ}
    (e₁ : HasEulerCharacteristic k U₁ a) (e₂ : HasEulerCharacteristic k U₂ b)
    (e₃ : HasEulerCharacteristic k ↥(U₁ ∩ U₂) c) :
    HasEulerCharacteristic k ↥(U₁ ∪ U₂) (a + b - c) := by
  let A : Set ↥(U₁ ∪ U₂) := subtypePreimage U₁ (U₁ ∪ U₂)
  let B : Set ↥(U₁ ∪ U₂) := subtypePreimage U₂ (U₁ ∪ U₂)
  have hA : IsOpen A := h₁.preimage continuous_subtypeVal
  have hB : IsOpen B := h₂.preimage continuous_subtypeVal
  have hcov : A ∪ B = Set.univ := by
    ext ⟨x, hx⟩
    simp only [A, B, subtypePreimage, Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    exact hx
  have hAB : A ∩ B = subtypePreimage (U₁ ∩ U₂) (U₁ ∪ U₂) := rfl
  refine hasEulerCharacteristic_of_isOpen_cover hA hB hcov ?_ ?_ ?_
  · exact e₁.homeomorph (nestedSubtypeHomeomorph subset_union_left).symm
  · exact e₂.homeomorph (nestedSubtypeHomeomorph subset_union_right).symm
  · rw [hAB]
    exact e₃.homeomorph
      (nestedSubtypeHomeomorph (inter_subset_left.trans subset_union_left)).symm

/-- Disjoint open subsets have additive Euler characteristic. -/
theorem hasEulerCharacteristic_disjoint_union_open {k : Type} [Field k]
    {V : Type} [TopologicalSpace V] {U₁ U₂ : Set V}
    (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) (hdisj : Disjoint U₁ U₂) {a b : ℤ}
    (e₁ : HasEulerCharacteristic k U₁ a) (e₂ : HasEulerCharacteristic k U₂ b) :
    HasEulerCharacteristic k ↥(U₁ ∪ U₂) (a + b) := by
  have hempty : IsEmpty ↥(U₁ ∩ U₂) := by
    refine ⟨fun x ↦ Set.disjoint_left.mp hdisj x.property.1 x.property.2⟩
  simpa using hasEulerCharacteristic_union_open h₁ h₂ e₁ e₂
    (HasEulerCharacteristic.empty (k := k) (X := ↥(U₁ ∩ U₂)))

/-- Any topological space with `FiniteHomology` over a field `k` has a unique Euler
characteristic. -/
theorem existsUnique_eulerCharacteristic_of_finiteHomology {k : Type} [Field k]
    {X : Type} [TopologicalSpace X] (hfin : (chain k X).FiniteHomology) :
    ∃! e : ℤ, HasEulerCharacteristic k X e := by
  obtain ⟨t, ht⟩ := AugmentedComplex.HasEulerCharacteristic.exists_characteristic hfin
  refine ⟨1 - t, ?_, fun e he ↦ hasEulerCharacteristic_unique he ?_⟩
  · change (chain k X).HasEulerCharacteristic (1 - (1 - t))
    simpa using ht
  · change (chain k X).HasEulerCharacteristic (1 - (1 - t))
    simpa using ht

/-- Every retract of a space with a rational Euler characteristic admits a unique rational
Euler characteristic. -/
theorem existsUnique_eulerCharacteristic_of_retract {X W : Type}
    [TopologicalSpace X] [TopologicalSpace W] (i : C(X, W)) (r : C(W, X))
    (hri : r.comp i = ContinuousMap.id X) (hW : ∃ e, HasEulerCharacteristic ℚ W e) :
    ∃! e : ℤ, HasEulerCharacteristic ℚ X e :=
  existsUnique_eulerCharacteristic_of_finiteHomology (finiteHomology_of_retract i r hri hW)

/-- Every compact smooth boundaryless manifold admits a unique rational Euler characteristic
(combining `Finiteness.finiteHomology_of_manifold` with `EulerOpenCover`). -/
theorem existsUnique_eulerCharacteristic_of_manifold {E H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (M : ModelWithCorners ℝ E H) [M.Boundaryless]
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] [CompactSpace X] [T2Space X]
    [IsManifold M ∞ X] :
    ∃! e : ℤ, HasEulerCharacteristic ℚ X e :=
  existsUnique_eulerCharacteristic_of_finiteHomology (finiteHomology_of_manifold M)

/-- A space whose augmented singular complex is concentrated in rank one at slot `n` has
Euler characteristic `1 - (-1) ^ n`. -/
theorem hasEulerCharacteristic_of_rankOneAt {k : Type} [Field k]
    {X : Type} [TopologicalSpace X] {n : ℕ}
    (h : AugmentedComplex.RankOneAt (chain k X) n) :
    HasEulerCharacteristic k X (1 - (-1 : ℤ) ^ n) := by
  have hfin : ∀ i : ℕ, FiniteDimensional k ((chain k X).H i) := fun i ↦ by
    by_cases hi : i = n
    · subst hi
      exact Module.Finite.equiv (Nonempty.some h.rank_one).symm
    · have : Subsingleton ((chain k X).H i) :=
        AugmentedComplex.vanishes_iff.mp (h.vanishes_elsewhere i hi)
      infer_instance
  have hzero : ∀ i : ℕ, i ≠ n → Module.finrank k ((chain k X).H i) = 0 := fun i hi ↦ by
    have : Subsingleton ((chain k X).H i) :=
      AugmentedComplex.vanishes_iff.mp (h.vanishes_elsewhere i hi)
    exact Module.finrank_zero_of_subsingleton
  have htop : Module.finrank k ((chain k X).H n) = 1 :=
    (Nonempty.some h.rank_one).finrank_eq.trans (Module.finrank_self k)
  have hsum_lt : ∀ m : ℕ, m < n → (chain k X).partialEulerSum m = 0 := by
    intro m hm
    induction m with
    | zero =>
      rw [AugmentedComplex.partialEulerSum, hzero 0 (by omega)]
      rfl
    | succ m ih =>
      rw [AugmentedComplex.partialEulerSum, ih (by omega), hzero (m + 1) (by omega)]
      simp
  have hsum_n : (chain k X).partialEulerSum n = (-1 : ℤ) ^ n := by
    cases n with
    | zero =>
      rw [AugmentedComplex.partialEulerSum, htop]
      simp
    | succ m =>
      rw [AugmentedComplex.partialEulerSum, hsum_lt m (Nat.lt_succ_self m), htop]
      simp
  have hchar : (chain k X).HasEulerCharacteristic ((chain k X).partialEulerSum n) :=
    AugmentedComplex.HasEulerCharacteristic.of_vanishing_above
      (fun i hi ↦ h.vanishes_elsewhere i (by omega)) hfin
  rw [hsum_n] at hchar
  change (chain k X).HasEulerCharacteristic (1 - (1 - (-1 : ℤ) ^ n))
  simpa using hchar

/-- Punctured `n`-dimensional Euclidean space `ℝⁿ \ {0}` has Euler characteristic
`1 - (-1) ^ n` over any field `k`. -/
theorem hasEulerCharacteristic_puncturedEuclidean {k : Type} [Field k] (n : ℕ) :
    HasEulerCharacteristic k (Punct (0 : Suspension.EuclideanSpaceModel n))
      (1 - (-1 : ℤ) ^ n) :=
  hasEulerCharacteristic_of_rankOneAt (Suspension.concentrated_at_origin (k := k) (n := n))

/-- Punctured four-dimensional Euclidean space `ℝ⁴ \ {0}` has Euler characteristic `0` over
any field `k`. -/
theorem hasEulerCharacteristic_puncturedEuclidean4 {k : Type} [Field k] :
    HasEulerCharacteristic k (Punct (0 : Suspension.EuclideanSpaceModel 4)) 0 := by
  simpa using hasEulerCharacteristic_puncturedEuclidean (k := k) 4

/-! ### Exact Betti Formula & Euler-Two Integral Homology Sphere Package -/

section FourManifoldHomology

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]

/-- Partial Euler sum computation at slot `5` for any closed simply connected topological
four-manifold: `partialEulerSum (chain ℚ X) 5 = -b₂(X) - 1`. -/
theorem partialEulerSum_five_fourManifold (P : EuclideanAtlas X 4) :
    (chain ℚ X).partialEulerSum 5 = -(Module.finrank ℚ ((chain ℚ X).H 3) : ℤ) - 1 := by
  let l := chain ℚ X
  have h₀ : ∀ n, l.Vanishes n → Module.finrank ℚ (l.H n) = 0 := fun n vn ↦ by
    have : Subsingleton (l.H n) := AugmentedComplex.vanishes_iff.mp vn
    exact Module.finrank_zero_of_subsingleton
  have htop : Module.finrank ℚ (l.H 5) = 1 :=
    (Nonempty.some (top_homology_rank_one (k := ℚ) P (by omega))).finrank_eq.trans
      (Module.finrank_self ℚ)
  change l.partialEulerSum 5 = -(Module.finrank ℚ (l.H 3) : ℤ) - 1
  repeat rw [AugmentedComplex.partialEulerSum]
  rw [h₀ 0 Suspension.vanishes_augmentation_of_nonempty,
    h₀ 1 Paths.vanishes_reduced_zero,
    h₀ 2 Paths.vanishes_first_homology,
    h₀ 4 (vanishes_below_top_degree P (by omega)), htop]
  push_cast
  ring

/-- **Exact four-manifold Euler characteristic formula**: on any closed simply connected
topological four-manifold `X` with rational Euler characteristic `e`,
`e = 2 + b₂(X)`. -/
theorem euler_eq_two_add_b2_of_simplyConnected_fourManifold
    (P : EuclideanAtlas X 4) {e : ℤ} (he : HasEulerCharacteristic ℚ X e) :
    e = 2 + (Module.finrank ℚ ((chain ℚ X).H 3) : ℤ) := by
  have habove : ∀ i ≥ 6, (chain ℚ X).Vanishes i := fun i hi ↦
    vanishes_above_dimension P (by omega)
  have hchar :=
    AugmentedComplex.HasEulerCharacteristic.of_vanishing_above (n := 5) habove he.finite
  have huniq : 1 - e = (chain ℚ X).partialEulerSum 5 :=
    AugmentedComplex.HasEulerCharacteristic.unique he hchar
  rw [partialEulerSum_five_fourManifold P] at huniq
  omega

/-- Every closed simply connected topological four-manifold with a rational Euler characteristic
satisfies `2 ≤ χ(X)`. -/
theorem two_le_euler_of_simplyConnected_fourManifold
    (P : EuclideanAtlas X 4) {e : ℤ} (he : HasEulerCharacteristic ℚ X e) :
    2 ≤ e := by
  have h := euler_eq_two_add_b2_of_simplyConnected_fourManifold P he
  omega

/-- Given `HasEulerCharacteristic ℚ X e` on a closed simply connected four-manifold, `e = 2`
holds if and only if rational `H₂(X; ℚ)` vanishes. -/
theorem euler_eq_two_iff_rational_H2_vanishes
    (P : EuclideanAtlas X 4) {e : ℤ} (he : HasEulerCharacteristic ℚ X e) :
    e = 2 ↔ (chain ℚ X).Vanishes 3 := by
  have hformula := euler_eq_two_add_b2_of_simplyConnected_fourManifold P he
  have : FiniteDimensional ℚ ((chain ℚ X).H 3) := he.finite 3
  constructor
  · intro he2
    have hb2 : Module.finrank ℚ ((chain ℚ X).H 3) = 0 := by omega
    exact AugmentedComplex.vanishes_iff.mpr (Module.finrank_zero_iff.mp hb2)
  · intro hvan
    have : Subsingleton ((chain ℚ X).H 3) := AugmentedComplex.vanishes_iff.mp hvan
    have hb2 : Module.finrank ℚ ((chain ℚ X).H 3) = 0 := Module.finrank_zero_of_subsingleton
    omega

/-- On a closed simply connected topological four-manifold, vanishing of `H₂(X; ℤ)` is
equivalent to vanishing of `H₂(X; ℚ)`. -/
theorem integral_H2_vanishes_iff_rational (P : EuclideanAtlas X 4) :
    (chain ℤ X).Vanishes 3 ↔ (chain ℚ X).Vanishes 3 := by
  constructor
  · exact rational_vanishing_of_integral (singular X)
  · intro hq
    exact (singular X).integral_vanishing hq fun _ _ ↦
      vanishes_below_top_degree P (by omega)

/-- On a closed simply connected topological four-manifold, rational `H₂(X; ℚ) = 0` is
sufficient to force `HasEulerCharacteristic ℚ X 2` (with no separate finiteness hypothesis). -/
theorem hasEulerCharacteristic_two_of_rational_H2_vanishes
    (P : EuclideanAtlas X 4) (hq : (chain ℚ X).Vanishes 3) :
    HasEulerCharacteristic ℚ X 2 := by
  have hfin : ∀ n : ℕ, FiniteDimensional ℚ ((chain ℚ X).H n) := by
    intro n
    by_cases h5 : n = 5
    · subst h5
      exact Module.Finite.equiv
        (Nonempty.some (top_homology_rank_one (k := ℚ) P (by omega))).symm
    · have hvan : (chain ℚ X).Vanishes n := by
        rcases lt_or_gt_of_ne h5 with hlt | hgt
        · interval_cases n
          · exact Suspension.vanishes_augmentation_of_nonempty
          · exact Paths.vanishes_reduced_zero
          · exact Paths.vanishes_first_homology
          · exact hq
          · exact vanishes_below_top_degree P (by omega)
        · exact vanishes_above_dimension P hgt
      have : Subsingleton ((chain ℚ X).H n) := AugmentedComplex.vanishes_iff.mp hvan
      infer_instance
  have hchar := AugmentedComplex.HasEulerCharacteristic.of_vanishing_above (n := 5)
    (fun i hi ↦ vanishes_above_dimension P (by omega)) hfin
  have : Subsingleton ((chain ℚ X).H 3) := AugmentedComplex.vanishes_iff.mp hq
  have hb2 : Module.finrank ℚ ((chain ℚ X).H 3) = 0 := Module.finrank_zero_of_subsingleton
  have hsum : (chain ℚ X).partialEulerSum 5 = 1 - 2 := by
    rw [partialEulerSum_five_fourManifold P, hb2]
    norm_num
  simpa [HasEulerCharacteristic, hsum] using hchar

/-- Unified package recording all local-orientation, top-degree duality, Euler-two, and
integral homology four-sphere consequences on a closed simply connected four-manifold. -/
structure IntegralHomologySpherePackage (X : Type) [TopologicalSpace X] [T2Space X] : Prop where
  /-- Integral local orientation package in dimension four. -/
  localOrientationInt : LocalOrientationPackage ℤ X 4
  /-- Rational local orientation package in dimension four. -/
  localOrientationRat : LocalOrientationPackage ℚ X 4
  /-- Integral top-degree duality package. -/
  topDualityInt : TopDegreeDualityPackage ℤ X 4
  /-- Rational top-degree duality package. -/
  topDualityRat : TopDegreeDualityPackage ℚ X 4
  /-- Rational Euler characteristic equals two. -/
  euler_two : HasEulerCharacteristic ℚ X 2
  /-- Rational `H₂` vanishes (slot `3` of the augmented complex). -/
  rational_H2_zero : (chain ℚ X).Vanishes 3
  /-- Integral homology is concentrated in rank one at slot `5` (degree four). -/
  concentrated_four : (chain ℤ X).RankOneAt 5
  /-- Integral homology four-sphere witness (`FourManifold.IntegralHomologySphere`). -/
  integralHomologySphere : IntegralHomologySphere X

/-- Build `IntegralHomologySpherePackage` from a `EuclideanAtlas X 4` and
`HasEulerCharacteristic ℚ X 2`. -/
theorem IntegralHomologySpherePackage.ofEulerTwo
    (P : EuclideanAtlas X 4) (e : HasEulerCharacteristic ℚ X 2) :
    IntegralHomologySpherePackage X where
  localOrientationInt := LocalOrientationPackage.ofAtlas P
  localOrientationRat := LocalOrientationPackage.ofAtlas P
  topDualityInt := TopDegreeDualityPackage.ofAtlas P (by omega)
  topDualityRat := TopDegreeDualityPackage.ofAtlas P (by omega)
  euler_two := e
  rational_H2_zero := rational_H2_vanishes P e
  concentrated_four := concentrated_degree_four P e
  integralHomologySphere := homology_sphere_of_euler_two P e

/-- Build `IntegralHomologySpherePackage` directly from vanishing rational `H₂`. -/
theorem IntegralHomologySpherePackage.ofRationalH2
    (P : EuclideanAtlas X 4) (hq : (chain ℚ X).Vanishes 3) :
    IntegralHomologySpherePackage X :=
  IntegralHomologySpherePackage.ofEulerTwo P
    (hasEulerCharacteristic_two_of_rational_H2_vanishes P hq)

/-- Build `IntegralHomologySpherePackage` directly from vanishing integral `H₂`. -/
theorem IntegralHomologySpherePackage.ofIntegralH2
    (P : EuclideanAtlas X 4) (hz : (chain ℤ X).Vanishes 3) :
    IntegralHomologySpherePackage X :=
  IntegralHomologySpherePackage.ofRationalH2 P
    ((integral_H2_vanishes_iff_rational P).mp hz)

end FourManifoldHomology

end LocalOrientationAndDuality

/-!
## Section 2: Punctured Four-Manifold Acyclicity & Polyhedral Contraction/Collapse
-/

section PunctureAndCollapse

/-- Bundled ANE-type open neighborhood extension for a continuous map from a compact subset
`K ⊆ Y` into a locally Euclidean space `X` (`PolyhedralExtension.agrees_on_domain`). -/
structure CompactNeighborhoodExtension {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (K : Set Y) (f : C(K, X)) where
  /-- Open neighborhood `U` containing `K`. -/
  openNbhd : Set Y
  /-- Inclusion `K ⊆ U`. -/
  subset : K ⊆ openNbhd
  /-- `U` is open in `Y`. -/
  isOpen : IsOpen openNbhd
  /-- Continuous extension `U → X`. -/
  extMap : C(openNbhd, X)
  /-- `extMap` agrees with `f` on `K`. -/
  agrees : ∀ x : K, f x = extMap ⟨x.val, subset x.prop⟩

/-- Construct a `CompactNeighborhoodExtension` for any continuous map from a compact subset
of a normal Hausdorff space into a nonempty locally Euclidean space. -/
def CompactNeighborhoodExtension.ofLocallyEuclidean {X Y : Type} [TopologicalSpace X]
    [Nonempty X] [TopologicalSpace Y] [NormalSpace Y] [T2Space Y]
    {K : Set Y} (f : C(K, X)) (hloc : LocallyEuclidean X) (hK : IsCompact K) :
    CompactNeighborhoodExtension K f := by
  have h := LocallyEuclidean.agrees_on_domain f hloc hK
  exact
    { openNbhd := h.choose
      subset := h.choose_spec.choose
      isOpen := h.choose_spec.choose_spec.1
      extMap := h.choose_spec.choose_spec.2.choose
      agrees := h.choose_spec.choose_spec.2.choose_spec }

/-- Unbundled ANE extension statement from `PolyhedralExtension.exists_extension`, restated cleanly
for downstream consumers. -/
theorem exists_open_extension_of_locallyEuclidean {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [NormalSpace Y] [T2Space Y] {K : Set Y}
    (hloc : LocallyEuclidean X) (hK : IsCompact K) (f : Y → X) (hf : ContinuousOn f K) :
    ∃ U : Set Y, K ⊆ U ∧ IsOpen U ∧ ∃ g : Y → X, ContinuousOn g U ∧ EqOn g f K :=
  LocallyEuclidean.exists_extension hloc hK f hf

/-- Bundled finite nerve approximation of the inclusion `K ⊆ U` of a nonempty compact subset
into an open set in a real normed space (`Contraction.Approximation.approximate_by_nerve`). -/
structure NerveApproximation {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K U : Set V) (hKU : K ⊆ U) where
  /-- Ambient simplex dimension `k` of the nerve carrier. -/
  dim : ℕ
  /-- The finite polyhedral subcomplex `B ⊆ Δᵏ`. -/
  subcomplex : Set (SingularChains.DomainSimplex dim)
  /-- Every point of `B` lies in a closed face contained in `B`. -/
  coveredByFaces : FaceEmbedding.CoveredByFaces subcomplex
  /-- Partition-of-unity map `K → B`. -/
  toNerve : C(K, subcomplex)
  /-- Barycentric realization map `B → U`. -/
  fromNerve : C(subcomplex, U)
  /-- Linear straight-line homotopy between `K ↪ U` and `fromNerve ∘ toNerve`. -/
  homotopic :
    Nonempty ((ContinuousMap.inclusion hKU).Homotopy (fromNerve.comp toNerve))

/-- Construct a `NerveApproximation` for any nonempty compact subset of an open set in a real
normed space. -/
def NerveApproximation.ofCompactSubset {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K U : Set V} (hU : IsOpen U) (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U) :
    NerveApproximation K U hKU := by
  have h := Approximation.approximate_by_nerve hU hK hne hKU
  exact
    { dim := h.choose
      subcomplex := h.choose_spec.choose
      coveredByFaces := h.choose_spec.choose_spec.1
      toNerve := h.choose_spec.choose_spec.2.choose
      fromNerve := h.choose_spec.choose_spec.2.choose_spec.choose
      homotopic := h.choose_spec.choose_spec.2.choose_spec.choose_spec }

/-- Transfer a polyhedral contraction system through a `NerveApproximation` to obtain a
null-homotopy of any continuous map `F : C(U, X)` restricted to `K`. -/
theorem NerveApproximation.nullHomotopy_of_contractionSystem {V X : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
    {K U : Set V} {hKU : K ⊆ U} (N : NerveApproximation K U hKU)
    (F : C(U, X)) (x : X)
    (H : SimplexHomotopy.SkeletalHomotopy.ContractionSystem x (fun _ ↦ True) N.dim) :
    Nonempty ((F.comp (ContinuousMap.inclusion hKU)).Homotopy (ContinuousMap.const K x)) := by
  have h1 : (F.comp (ContinuousMap.inclusion hKU)).Homotopic
      ((F.comp N.fromNerve).comp N.toNerve) := by
    simpa [ContinuousMap.comp_assoc] using
      ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl F) N.homotopic
  have h2 : (F.comp N.fromNerve).Homotopic (ContinuousMap.const N.subcomplex x) :=
    FaceEmbedding.exists_contraction H (F.comp N.fromNerve) (fun _ _ ↦ trivial) N.coveredByFaces
  exact ContinuousMap.Homotopic.trans h1
    (ContinuousMap.Homotopic.comp h2 (ContinuousMap.Homotopic.refl N.toNerve))

/-- Any two continuous maps from a compact second-countable Hausdorff space `Z` into a
locally Euclidean simply connected acyclic target `Y` are homotopic. -/
theorem compactMaps_homotopic_of_acyclic {Z Y : Type} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (hloc : LocallyEuclidean Y)
    (hacyc : ∀ i : ℕ, Subsingleton (SingularChains.Homology ℤ Y (i + 1)))
    (f g : C(Z, Y)) :
    Nonempty (f.Homotopy g) := by
  let y₀ : Y := Classical.arbitrary Y
  have hf : f.Homotopic (ContinuousMap.const Z y₀) :=
    hloc.nullHomotopic_of_acyclic y₀ hacyc f
  have hg : g.Homotopic (ContinuousMap.const Z y₀) :=
    hloc.nullHomotopic_of_acyclic y₀ hacyc g
  exact ContinuousMap.Homotopic.trans hf (ContinuousMap.Homotopic.symm hg)

/-- A space admitting a `ContractionTo p` is `ContractibleSpace`. -/
theorem contractibleSpace_of_contractionTo {Y : Type} [TopologicalSpace Y]
    {p : Y} (h : Nonempty (SingularChains.Chains.ContractionTo p)) :
    ContractibleSpace Y :=
  (contractible_iff_id_nullhomotopic Y).mpr ⟨p, h⟩

/-- Unified puncture-acyclicity and ball-chart exterior-collapse package on a topological
four-manifold `X`, bridging `PuncturedManifold`, `AcyclicPuncture`, `PolyhedralExtension`,
`Contraction`, and `Collapse`. -/
structure PunctureCollapsePackage (X : Type) [TopologicalSpace X] [T2Space X] where
  /-- Coordinate chart `ℝ⁴ ↪ X` whose unit ball interior is removed and exterior collapsed. -/
  chart : BallChart X
  /-- The punctured manifold `X \ {chart.center}` is simply connected. -/
  simplyConnected_puncture : SimplyConnectedSpace (↥chart.puncture)
  /-- All positive integral homology groups of `X \ {chart.center}` vanish (`acyclic_puncture`). -/
  acyclic_puncture :
    ∀ n : ℕ, Subsingleton (SingularChains.Homology ℤ (↥chart.puncture) (n + 1))
  /-- The punctured manifold is locally Euclidean (`locallyEuclidean_open`). -/
  locallyEuclidean_puncture : LocallyEuclidean (↥chart.puncture)
  /-- Continuous retraction `X \ {center} → chart.exterior` fixing `chart.exterior` pointwise. -/
  retraction : C(chart.puncture, chart.exterior)
  /-- The retraction is the identity on `chart.exterior`. -/
  retraction_eq :
    ∀ x : chart.exterior, retraction ⟨x.val, chart.exterior_subset_puncture x.prop⟩ = x
  /-- Chosen basepoint in `chart.exterior`. -/
  basepoint : chart.exterior
  /-- Explicit contraction of `chart.exterior` to `basepoint` (`exterior_contracts`). -/
  contraction : Nonempty (SingularChains.Chains.ContractionTo basepoint)

namespace PunctureCollapsePackage

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- Construct `PunctureCollapsePackage` from a local-homology Euclidean atlas and vanishing of
positive integral homology away from degree four. -/
def ofHomology [CompactSpace X] [SecondCountableTopology X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : OAI.AlgebraicTopology.LocalHomology.HasEuclideanAtlas X (3 + 1))
    (t : ∀ i : ℕ, i + 1 ≠ 4 → Subsingleton (SingularChains.Homology ℤ X (i + 1))) :
    PunctureCollapsePackage X := by
  let s : BallChart X := (BallChart.exists_chart h).some
  have hret := s.exists_retraction
  have hne := s.exterior_nonempty
  let p : s.exterior := ⟨hne.choose, hne.choose_spec⟩
  exact
    { chart := s
      simplyConnected_puncture := s.simplyConnected_puncture
      acyclic_puncture := s.acyclic_puncture h t
      locallyEuclidean_puncture := BallChart.locallyEuclidean_open h isOpen_compl_singleton
      retraction := hret.choose
      retraction_eq := hret.choose_spec
      basepoint := p
      contraction := s.exterior_contracts h t p }

/-- Construct `PunctureCollapsePackage` on any closed simply connected topological four-manifold
with vanishing integral `H₂(X; ℤ) = 0`. -/
def ofH2 [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [CompactSpace X] [SimplyConnectedSpace X]
    (h₂ : Subsingleton (SingularChains.Homology ℤ X 2)) :
    PunctureCollapsePackage X := by
  haveI : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) X
  haveI : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) X
  have atlas : OAI.AlgebraicTopology.LocalHomology.HasEuclideanAtlas X (3 + 1) :=
    hasEuclideanAtlas
  refine ofHomology atlas fun i hi ↦ ?_
  rcases i with _ | _ | _ | _ | i
  · exact SingularChains.Paths.vanishes_first ℤ
  · exact h₂
  · exact OAI.AlgebraicTopology.LocalHomology.Orientation.vanishes_below_top ℤ atlas
  · exact (hi rfl).elim
  · exact OAI.AlgebraicTopology.LocalHomology.Orientation.vanishes_above_dimension ℤ atlas _
      (by omega)

/-- Construct `PunctureCollapsePackage` on any closed simply connected topological four-manifold
with rational Euler characteristic two. -/
def ofEulerTwo [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [CompactSpace X]
    [SimplyConnectedSpace X] (e : HasEulerCharacteristic ℚ X 2) :
    PunctureCollapsePackage X :=
  ofH2 (H2_of_euler e)

variable (P : PunctureCollapsePackage X)

/-- The chart exterior is contractible. -/
theorem contractible_exterior : ContractibleSpace (↥P.chart.exterior) :=
  contractibleSpace_of_contractionTo P.contraction

/-- Every continuous map from a compact second-countable Hausdorff space into the punctured
manifold is null-homotopic to any chosen point `x : P.chart.puncture`. -/
theorem maps_to_puncture_nullHomotopic {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [CompactSpace Z] [SecondCountableTopology Z] (x : P.chart.puncture)
    (f : C(Z, P.chart.puncture)) :
    Nonempty (f.Homotopy (ContinuousMap.const Z x)) := by
  have := P.simplyConnected_puncture
  exact P.locallyEuclidean_puncture.nullHomotopic_of_acyclic x P.acyclic_puncture f

/-- Any two continuous maps from a compact second-countable Hausdorff space into the punctured
manifold are homotopic. -/
theorem maps_to_puncture_homotopic {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [CompactSpace Z] [SecondCountableTopology Z] (f g : C(Z, P.chart.puncture)) :
    Nonempty (f.Homotopy g) := by
  have := P.simplyConnected_puncture
  exact compactMaps_homotopic_of_acyclic P.locallyEuclidean_puncture P.acyclic_puncture f g

/-- Homotopy extension property from the chart exterior to all of `X`
(`Collapse.BallChart.homotopy_extension`). -/
theorem homotopy_extension_from_exterior {Z : Type} [TopologicalSpace Z]
    (T : C(X, Z)) (F : C(I × P.chart.exterior, Z))
    (h0 : ∀ x : P.chart.exterior, F (0, x) = T x.val) :
    ∃ H : C(I × X, Z),
      (∀ x : X, H (0, x) = T x) ∧ ∀ (t : I) (x : P.chart.exterior), H (t, x.val) = F (t, x) :=
  P.chart.homotopy_extension T F h0

/-- The closed unit ball in `fourSpace` is homeomorphic to `P.chart.closedBallImage`. -/
def closedBallHomeomorph :
    BallChart.closedUnitBall ≃ₜ (↥P.chart.closedBallImage) :=
  P.chart.closedBallHomeomorph

/-- Topological decomposition properties of the chart ball, its interior, exterior, and
puncture (`Collapse`). -/
theorem ball_decomposition :
    P.chart.exterior ⊆ P.chart.puncture ∧
      P.chart.closedBallImage ∪ P.chart.exterior = Set.univ ∧
      IsClosed P.chart.closedBallImage ∧
      IsOpen P.chart.interiorImage ∧
      IsClosed P.chart.exterior :=
  ⟨P.chart.exterior_subset_puncture, P.chart.closedBall_union_exterior,
    P.chart.isClosed_image, P.chart.isOpen_interior, P.chart.isClosed_exterior⟩

/-- The retraction on `P.chart.puncture` exhibits `P.chart.exterior` as a retract of the
punctured manifold. -/
theorem retraction_comp_inclusion :
    P.retraction.comp (ContinuousMap.inclusion P.chart.exterior_subset_puncture) =
      ContinuousMap.id P.chart.exterior :=
  ContinuousMap.ext P.retraction_eq

/-- Simple connectivity of the punctured manifold `X \ {s.center}` for any four-dimensional
`BallChart X`, proved directly from `PuncturedManifold.simplyConnected_of_union` and
`puncturedSpace.simplyConnected`. -/
theorem simplyConnected_puncture_of_ballChart [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (s : BallChart X) :
    SimplyConnectedSpace (↥s.puncture) := by
  have : ContractibleSpace (↥s.chartImage) :=
    s.openEmbedding.isEmbedding.toHomeomorph.symm.contractibleSpace
  have : SimplyConnectedSpace (↥(s.puncture ∩ s.chartImage)) := by
    rw [← s.image_puncture]
    exact (s.openEmbedding.isEmbedding.homeomorphImage
      (puncturedSet (0 : fourSpace))).toHomotopyEquiv.simplyConnectedSpace_iff.mp
      puncturedSpace.simplyConnected
  exact simplyConnected_of_union isOpen_compl_singleton s.openEmbedding.isOpen_range
    s.puncture_union_image

/-- Bundled puncture-cover properties recorded by a `PunctureCollapsePackage`. -/
theorem puncture_union_cover_properties :
    SimplyConnectedSpace (↥puncturedSpace) ∧
      P.chart.puncture ∪ P.chart.chartImage = Set.univ ∧
      SimplyConnectedSpace (↥P.chart.puncture) :=
  ⟨puncturedSpace.simplyConnected, P.chart.puncture_union_image, P.simplyConnected_puncture⟩

end PunctureCollapsePackage

end PunctureAndCollapse

/-!
## Section 3: Euler-Characteristic Homotopy 4-Sphere Recognition Package
-/

section SphereEulerAndRecognition

/-- A chosen north pole on `S⁴`. -/
def northPole : S4 :=
  let hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  ⟨hne.choose, hne.choose_spec⟩

/-- The antipodal south pole `-northPole` on `S⁴`. -/
def southPole : S4 :=
  ⟨-northPole.val, by
    rw [mem_sphere_zero_iff_norm, norm_neg, ← mem_sphere_zero_iff_norm]
    exact northPole.property⟩

/-- The north and south poles on `S⁴` are distinct. -/
theorem northPole_ne_southPole : northPole ≠ southPole := by
  intro h
  have hval : northPole.val = -northPole.val := congrArg Subtype.val h
  have hzero : northPole.val = 0 := by
    have h2 : (2 : ℝ) • northPole.val = 0 := by
      rw [two_smul]
      calc northPole.val + northPole.val = northPole.val + (-northPole.val) := by rw [← hval]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hnorm : ‖northPole.val‖ = 1 := mem_sphere_zero_iff_norm.mp northPole.property
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Stereographic projection homeomorphically identifies `S⁴ \ {x}` with `ℝ⁴` for any
point `x ∈ S⁴`. -/
def puncturedS4HomeomorphEuclidean4 (x : S4) :
    ↥(puncturedSet x) ≃ₜ EuclideanSpace ℝ (Fin 4) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  let f := stereographic' 4 x
  exact ((Homeomorph.setCongr (by rw [show f.source = {x}ᶜ from stereographic'_source ..])).trans
    f.toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (show f.target = Set.univ from stereographic'_target ..)).trans
      (Homeomorph.Set.univ _))

/-- Punctured `S⁴ \ {x}` is contractible. -/
theorem contractible_puncturedS4 (x : S4) : ContractibleSpace ↥(puncturedSet x) :=
  (puncturedS4HomeomorphEuclidean4 x).contractibleSpace_iff.mpr inferInstance

/-- Removing two distinct points `x ≠ y` from `S⁴` yields a space homeomorphic to
`ℝ⁴ \ {0}` (`Punct (0 : EuclideanSpaceModel 4)`). -/
def twicePuncturedS4HomeomorphPunctured4 {x y : S4} (hxy : x ≠ y) :
    ↥(puncturedSet x ∩ puncturedSet y) ≃ₜ Punct (0 : Suspension.EuclideanSpaceModel 4) := by
  let e : ↥(puncturedSet x) ≃ₜ EuclideanSpace ℝ (Fin 4) := puncturedS4HomeomorphEuclidean4 x
  let y' : ↥(puncturedSet x) := ⟨y, fun h ↦ hxy h.symm⟩
  let e₁ : ↥(puncturedSet x ∩ puncturedSet y) ≃ₜ ↥(puncturedSet y') :=
    { toFun := fun w ↦ ⟨⟨w.val, w.property.1⟩, fun h ↦ w.property.2 (congrArg Subtype.val h)⟩
      invFun := fun w ↦ ⟨w.val.val, w.val.property, fun h ↦ w.property (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e₂ : ↥(puncturedSet y') ≃ₜ Punct (e y') :=
    Suspension.puncturedHomeomorph e rfl
  let e₃ : Punct (e y') ≃ₜ Punct (0 : EuclideanSpace ℝ (Fin 4)) :=
    Suspension.puncturedHomeomorph (Homeomorph.addRight (-e y')) (add_neg_cancel (e y'))
  let lin : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Suspension.EuclideanSpaceModel 4 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Suspension.EuclideanSpaceModel])
  let e₄ : Punct (0 : EuclideanSpace ℝ (Fin 4)) ≃ₜ Punct (0 : Suspension.EuclideanSpaceModel 4) :=
    Suspension.puncturedHomeomorph lin.toHomeomorph (map_zero lin)
  exact e₁.trans (e₂.trans (e₃.trans e₄))

/-- **Euler characteristic of the standard four-sphere**: over any field `k`,
`HasEulerCharacteristic k S⁴ 2`, proved directly from the stereographic two-chart open cover
`S⁴ = (S⁴ \ {N}) ∪ (S⁴ \ {S})`. -/
theorem hasEulerCharacteristic_S4 (k : Type) [Field k] :
    HasEulerCharacteristic k S4 2 := by
  have hcov : puncturedSet northPole ∪ puncturedSet southPole = Set.univ := by
    ext z
    simp only [puncturedSet, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    by_cases hz : z = northPole
    · exact Or.inr (hz ▸ northPole_ne_southPole)
    · exact Or.inl hz
  have : ContractibleSpace ↥(puncturedSet northPole) := contractible_puncturedS4 northPole
  have : ContractibleSpace ↥(puncturedSet southPole) := contractible_puncturedS4 southPole
  have hN : HasEulerCharacteristic k (puncturedSet northPole) 1 :=
    HasEulerCharacteristic.contractible
  have hS : HasEulerCharacteristic k (puncturedSet southPole) 1 :=
    HasEulerCharacteristic.contractible
  have hNS : HasEulerCharacteristic k ↥(puncturedSet northPole ∩ puncturedSet southPole) 0 :=
    (hasEulerCharacteristic_iff_homeomorph
      (twicePuncturedS4HomeomorphPunctured4 northPole_ne_southPole) 0).mpr
      hasEulerCharacteristic_puncturedEuclidean4
  simpa using hasEulerCharacteristic_of_isOpen_cover isOpen_compl_singleton
    isOpen_compl_singleton hcov hN hS hNS

/-- The standard four-sphere `S⁴` is simply connected, proved directly from the stereographic
two-chart open cover via `PuncturedManifold.simplyConnected_union` and
`puncturedSpace.simplyConnected`. -/
theorem simplyConnectedSpace_S4 : SimplyConnectedSpace S4 := by
  have hcov : puncturedSet northPole ∪ puncturedSet southPole = Set.univ := by
    ext z
    simp only [puncturedSet, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    by_cases hz : z = northPole
    · exact Or.inr (hz ▸ northPole_ne_southPole)
    · exact Or.inl hz
  have : ContractibleSpace ↥(puncturedSet northPole) := contractible_puncturedS4 northPole
  have : ContractibleSpace ↥(puncturedSet southPole) := contractible_puncturedS4 southPole
  have h4 : Punct (0 : Suspension.EuclideanSpaceModel 4) ≃ₜ ↥puncturedSpace := by
    let lin : Suspension.EuclideanSpaceModel 4 ≃L[ℝ] fourSpace :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Suspension.EuclideanSpaceModel, fourSpace])
    exact Suspension.puncturedHomeomorph lin.toHomeomorph (map_zero lin)
  have : PathConnectedSpace ↥(puncturedSet northPole ∩ puncturedSet southPole) := by
    have hconn : PathConnectedSpace (↥puncturedSpace) :=
      letI := puncturedSpace.simplyConnected; inferInstance
    let e := (twicePuncturedS4HomeomorphPunctured4 northPole_ne_southPole).trans h4
    exact e.symm.surjective.pathConnectedSpace e.symm.continuous
  exact simplyConnected_union isOpen_compl_singleton isOpen_compl_singleton hcov

/-- Any topological space homotopy equivalent to `S⁴` has Euler characteristic `2` over every
field `k`. -/
theorem hasEulerCharacteristic_two_of_homotopyEquiv_S4 (k : Type) [Field k]
    {X : Type} [TopologicalSpace X] (he : Nonempty (ContinuousMap.HomotopyEquiv X S4)) :
    HasEulerCharacteristic k X 2 :=
  HasEulerCharacteristic.homotopyEquiv he.some.symm (hasEulerCharacteristic_S4 k)

/-- Bundled collapse-to-`S⁴` recognition package combining a `PunctureCollapsePackage X` with a
punctured-sphere homeomorphism, the explicit collapse quotient map `X → S⁴`, and the resulting
homotopy equivalence `X ≃ₕ S⁴` (`Recognition.BallChart.collapse` and
`homotopyEquiv_of_collapse`). -/
structure CollapseRecognitionPackage (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] where
  /-- The underlying puncture-collapse package. -/
  punctureCollapse : PunctureCollapsePackage X
  /-- Pole on `S⁴` receiving the collapsed chart exterior. -/
  pole : S4
  /-- Homeomorphism identifying the open chart ball interior with `S⁴ \ {pole}`. -/
  interiorHomeomorph :
    (↥punctureCollapse.chart.interiorImage) ≃ₜ (↥(puncturedSet pole))
  /-- Explicit continuous collapse map `X → S⁴` collapsing `chart.exterior` to `pole`. -/
  collapseMap : C(X, S4)
  /-- The collapse map is surjective. -/
  surjective_collapseMap : Surjective collapseMap
  /-- Exact fiber relation of the collapse map. -/
  collapseMap_eq_iff :
    ∀ x y : X, collapseMap x = collapseMap y ↔
      x = y ∨ x ∈ punctureCollapse.chart.exterior ∧ y ∈ punctureCollapse.chart.exterior
  /-- Resulting homotopy equivalence `X ≃ₕ S⁴`. -/
  homotopyEquiv_S4 : Nonempty (ContinuousMap.HomotopyEquiv X S4)

/-- Build `CollapseRecognitionPackage` from any `PunctureCollapsePackage` on a compact Hausdorff
space. -/
def CollapseRecognitionPackage.ofPunctureCollapse {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] (P : PunctureCollapsePackage X) :
    CollapseRecognitionPackage X := by
  have hsph := P.chart.homeomorphic_punctured_sphere
  let z : S4 := hsph.choose
  let H : (↥P.chart.interiorImage) ≃ₜ (↥(puncturedSet z)) := hsph.choose_spec.some
  have hcol := BallChart.collapse P.chart z H
  exact
    { punctureCollapse := P
      pole := z
      interiorHomeomorph := H
      collapseMap := hcol.choose
      surjective_collapseMap := hcol.choose_spec.1
      collapseMap_eq_iff := hcol.choose_spec.2
      homotopyEquiv_S4 :=
        BallChart.homotopyEquiv_of_collapse P.chart z H P.basepoint P.contraction.some }

/-- One-stop Euler-characteristic recognition package for a closed simply connected topological
four-manifold (`Main` + `Recognition`). -/
structure EulerRecognitionPackage (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [CompactSpace X] [T2Space X]
    [SimplyConnectedSpace X] where
  /-- Augmented-singular Euclidean atlas (`Main.euclideanAtlas`). -/
  atlas : EuclideanAtlas X 4
  /-- Local-homology Euclidean atlas (`Main.hasEuclideanAtlas`). -/
  localAtlas : OAI.AlgebraicTopology.LocalHomology.HasEuclideanAtlas X 4
  /-- Rational Euler characteristic equals two. -/
  euler_two : HasEulerCharacteristic ℚ X 2
  /-- Vanishing of rational `H₂(X; ℚ)`. -/
  rational_H2_zero : Subsingleton (SingularChains.Homology ℚ X 2)
  /-- Vanishing of integral `H₂(X; ℤ)`. -/
  integral_H2_zero : Subsingleton (SingularChains.Homology ℤ X 2)
  /-- Integral homology four-sphere structure. -/
  integralHomologySphere : IntegralHomologySphere X
  /-- Puncture-collapse package. -/
  punctureCollapse : PunctureCollapsePackage X
  /-- Collapse-to-`S⁴` recognition package. -/
  collapseRecognition : CollapseRecognitionPackage X
  /-- Homotopy equivalence with `S⁴`. -/
  homotopyEquiv_S4 : Nonempty (ContinuousMap.HomotopyEquiv X S4)

section EulerRecognitionConstructors

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [CompactSpace X] [T2Space X] [SimplyConnectedSpace X]

/-- Construct `EulerRecognitionPackage` from `HasEulerCharacteristic ℚ X 2`. -/
def EulerRecognitionPackage.ofEulerTwo (e : HasEulerCharacteristic ℚ X 2) :
    EulerRecognitionPackage X :=
  let h2Z : Subsingleton (SingularChains.Homology ℤ X 2) := H2_of_euler e
  let h2Q : Subsingleton (SingularChains.Homology ℚ X 2) :=
    AugmentedComplex.vanishes_iff.mp (rational_H2_vanishes euclideanAtlas e)
  let pc := PunctureCollapsePackage.ofEulerTwo e
  let cr := CollapseRecognitionPackage.ofPunctureCollapse pc
  { atlas := euclideanAtlas
    localAtlas := hasEuclideanAtlas
    euler_two := e
    rational_H2_zero := h2Q
    integral_H2_zero := h2Z
    integralHomologySphere := homology_sphere_of_euler_two euclideanAtlas e
    punctureCollapse := pc
    collapseRecognition := cr
    homotopyEquiv_S4 := homotopyEquiv_sphere_of_euler e }

/-- Construct `EulerRecognitionPackage` from vanishing rational `H₂(X; ℚ)`. -/
def EulerRecognitionPackage.ofRationalH2 (h2Q : Subsingleton (SingularChains.Homology ℚ X 2)) :
    EulerRecognitionPackage X :=
  EulerRecognitionPackage.ofEulerTwo
    (hasEulerCharacteristic_two_of_rational_H2_vanishes euclideanAtlas
      (AugmentedComplex.vanishes_iff.mpr h2Q))

/-- Construct `EulerRecognitionPackage` from vanishing integral `H₂(X; ℤ)`. -/
def EulerRecognitionPackage.ofIntegralH2 (h2Z : Subsingleton (SingularChains.Homology ℤ X 2)) :
    EulerRecognitionPackage X :=
  EulerRecognitionPackage.ofRationalH2
    (AugmentedComplex.vanishes_iff.mp
      ((integral_H2_vanishes_iff_rational euclideanAtlas).mp
        (AugmentedComplex.vanishes_iff.mpr h2Z)))

/-- Construct `EulerRecognitionPackage` from a homotopy equivalence `X ≃ₕ S⁴`. -/
def EulerRecognitionPackage.ofHomotopyEquivS4
    (he : Nonempty (ContinuousMap.HomotopyEquiv X S4)) :
    EulerRecognitionPackage X :=
  EulerRecognitionPackage.ofEulerTwo (hasEulerCharacteristic_two_of_homotopyEquiv_S4 ℚ he)

/-- **Euler-two recognition equivalence**: a closed simply connected topological four-manifold
is homotopy equivalent to `S⁴` if and only if its rational Euler characteristic is `2`. -/
theorem homotopyEquiv_S4_iff_euler_two :
    Nonempty (ContinuousMap.HomotopyEquiv X S4) ↔ HasEulerCharacteristic ℚ X 2 :=
  ⟨hasEulerCharacteristic_two_of_homotopyEquiv_S4 ℚ, homotopyEquiv_sphere_of_euler⟩

/-- **Integral `H₂` recognition equivalence**: a closed simply connected topological
four-manifold is homotopy equivalent to `S⁴` if and only if `H₂(X; ℤ) = 0`. -/
theorem homotopyEquiv_S4_iff_integral_H2 :
    Nonempty (ContinuousMap.HomotopyEquiv X S4) ↔
      Subsingleton (SingularChains.Homology ℤ X 2) :=
  ⟨fun h ↦ (EulerRecognitionPackage.ofHomotopyEquivS4 h).integral_H2_zero,
    homotopyEquiv_sphere_of_H2⟩

/-- **Rational `H₂` recognition equivalence**: a closed simply connected topological
four-manifold is homotopy equivalent to `S⁴` if and only if `H₂(X; ℚ) = 0`. -/
theorem homotopyEquiv_S4_iff_rational_H2 :
    Nonempty (ContinuousMap.HomotopyEquiv X S4) ↔
      Subsingleton (SingularChains.Homology ℚ X 2) :=
  ⟨fun h ↦ (EulerRecognitionPackage.ofHomotopyEquivS4 h).rational_H2_zero,
    fun h ↦ (EulerRecognitionPackage.ofRationalH2 h).homotopyEquiv_S4⟩

/-- **Integral homology sphere recognition equivalence**: a closed simply connected topological
four-manifold is homotopy equivalent to `S⁴` if and only if it satisfies
`FourManifold.IntegralHomologySphere X`. -/
theorem homotopyEquiv_S4_iff_integralHomologySphere :
    Nonempty (ContinuousMap.HomotopyEquiv X S4) ↔ IntegralHomologySphere X :=
  ⟨fun h ↦ (EulerRecognitionPackage.ofHomotopyEquivS4 h).integralHomologySphere,
    fun h ↦ homotopyEquiv_sphere_of_H2 (h.vanishes 2 (by decide) (by decide))⟩

end EulerRecognitionConstructors

end SphereEulerAndRecognition

/-!
## Section 4: Mathlib Singular Homology Equivalence & Recognition Bridge
-/

section MathlibBridge

/-- Bundled comparison between Mathlib's singular chain complex / homology and the recognition
library's `SingularChains` complex (`MathlibComparison` + `MathlibRecognition`). -/
structure MathlibChainComparisonPackage (R : Type) [CommRing R] (X : Type)
    [TopologicalSpace X] where
  /-- Standard simplex homeomorphism in each degree `n`. -/
  simplexHomeo : ∀ n : ℕ, Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ SingularChains.DomainSimplex n
  /-- Bijection between Mathlib singular `n`-simplices and library `SingularSimplex X n`. -/
  simplexBijection :
    ∀ n : ℕ, (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ ≃ SingularChains.SingularSimplex X n
  /-- Chain map from Mathlib singular chains to library singular chains. -/
  toChainsMap :
    ∀ n : ℕ, ((TauCeti.singularChains R).obj (TopCat.of X)).X n →ₗ[R]
      SingularChains.Chains R X n
  /-- Inverse chain map from library singular chains to Mathlib singular chains. -/
  ofChainsMap :
    ∀ n : ℕ, SingularChains.Chains R X n →ₗ[R]
      ((TauCeti.singularChains R).obj (TopCat.of X)).X n
  /-- Degreewise linear equivalence of chain groups. -/
  chainsIso :
    ∀ n : ℕ, ((TauCeti.singularChains R).obj (TopCat.of X)).X n ≃ₗ[R]
      SingularChains.Chains R X n
  /-- Degreewise compatibility with boundary differentials. -/
  comm_d :
    ∀ (n : ℕ) (x : ((TauCeti.singularChains R).obj (TopCat.of X)).X (n + 1)),
      chainsIso n
          (HomologicalComplex.d ((TauCeti.singularChains R).obj (TopCat.of X)) (n + 1) n x) =
        SingularChains.Chains.boundary R n (chainsIso (n + 1) x)
  /-- Degreewise linear equivalence of singular homology groups. -/
  homologyIso : ∀ n : ℕ, singularHomology R X n ≃ₗ[R] SingularChains.Homology R X n

namespace MathlibChainComparisonPackage

variable (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]

/-- The canonical chain- and homology-level comparison package built from
`MathlibComparison` and `MathlibRecognition`. -/
def mkDefault : MathlibChainComparisonPackage R X where
  simplexHomeo n := simplexHomeomorph (Fin (n + 1))
  simplexBijection n := simplexEquiv X n
  toChainsMap n := toChains R X n
  ofChainsMap n := ofChains R X n
  chainsIso n := chainsEquiv R X n
  comm_d n x := chainsEquiv_d R n x
  homologyIso n := singularHomologyEquiv R X n

/-- `toChains` followed by `ofChains` is the identity on Mathlib singular chains. -/
theorem ofChains_comp_toChains (n : ℕ) :
    (ofChains R X n).comp (toChains R X n) = LinearMap.id :=
  LinearMap.ext fun x ↦ (chainsEquiv R X n).symm_apply_apply x

/-- `ofChains` followed by `toChains` is the identity on library singular chains. -/
theorem toChains_comp_ofChains (n : ℕ) :
    (toChains R X n).comp (ofChains R X n) = LinearMap.id :=
  LinearMap.ext fun x ↦ (chainsEquiv R X n).apply_symm_apply x

/-- `simplexHomeomorph` respects simplicial coordinate maps on standard simplices. -/
theorem simplexHomeo_natural {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ)
    (t : Convexity.StdSimplex ℝ ι) :
    simplexHomeomorph κ (t.map f) =
      SimplexGeometry.simplexSet.map f (simplexHomeomorph ι t) :=
  simplexHomeomorph_map f t

/-- `simplexEquiv` intertwines Mathlib simplicial face maps with library `facet` composition. -/
theorem simplexBijection_face {n : ℕ} (i : Fin (n + 2))
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    simplexEquiv X n ((TopCat.toSSet.obj (TopCat.of X)).δ i s) =
      (simplexEquiv X (n + 1) s).comp (SingularChains.facet i) :=
  simplexEquiv_δ i s

/-- Over any field `k`, Mathlib singular homology and library singular homology have identical
`finrank` in every degree. -/
theorem finrank_singularHomology_eq (k : Type) [Field k] (n : ℕ) :
    Module.finrank k (singularHomology k X n) =
      Module.finrank k (SingularChains.Homology k X n) :=
  (singularHomologyEquiv k X n).finrank_eq

/-- Finiteness of Mathlib singular homology is equivalent to finiteness of library singular
homology in every degree. -/
theorem finite_singularHomology_iff (n : ℕ) :
    Module.Finite R (singularHomology R X n) ↔
      Module.Finite R (SingularChains.Homology R X n) :=
  ⟨fun _ ↦ Module.Finite.equiv (singularHomologyEquiv R X n),
    fun _ ↦ Module.Finite.equiv (singularHomologyEquiv R X n).symm⟩

/-- Vanishing of Mathlib singular homology in positive degree `n + 1` is equivalent to
vanishing of the augmented singular chain complex in slot `n + 2`. -/
theorem isZero_singularHomology_succ_iff_vanishes (n : ℕ) :
    Limits.IsZero (singularHomology R X (n + 1)) ↔ (chain R X).Vanishes (n + 2) :=
  (isZero_singularHomology_iff R X (n + 1)).trans
    (AugmentedComplex.vanishes_iff (A := chain R X) (n := n + 2)).symm

end MathlibChainComparisonPackage

/-- The alternating rational Betti sum through degree four in Mathlib singular homology:
`∑_{i=0}^4 (-1)^i dim_ℚ H_i(X; ℚ)`. -/
def mathlibEulerChar4 (X : Type) [TopologicalSpace X] : ℤ :=
  ∑ i ∈ Finset.range 5, (-1 : ℤ) ^ i * (Module.finrank ℚ (singularHomology ℚ X i) : ℤ)

section MathlibFourManifoldBridge

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [CompactSpace X] [T2Space X] [SimplyConnectedSpace X]

/-- Exact formula for `mathlibEulerChar4 X` on any closed simply connected topological
four-manifold: `mathlibEulerChar4 X = 2 + dim_ℚ H₂(X; ℚ)`. -/
theorem mathlibEulerChar4_eq_two_add_b2 :
    mathlibEulerChar4 X = 2 + (Module.finrank ℚ (singularHomology ℚ X 2) : ℤ) := by
  have h1 : Module.finrank ℚ (singularHomology ℚ X 1) = 0 := by
    have := ModuleCat.isZero_iff_subsingleton.mp (isZero_singularHomology_one ℚ X)
    exact Module.finrank_zero_of_subsingleton
  have h3 : Module.finrank ℚ (singularHomology ℚ X 3) = 0 := by
    have := ModuleCat.isZero_iff_subsingleton.mp (isZero_singularHomology_three (X := X) ℚ)
    exact Module.finrank_zero_of_subsingleton
  unfold mathlibEulerChar4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, finrank_singularHomology_zero,
    h1, h3, finrank_singularHomology_four]
  omega

/-- On any closed simply connected topological four-manifold, `2 ≤ mathlibEulerChar4 X`. -/
theorem two_le_mathlibEulerChar4 : 2 ≤ mathlibEulerChar4 X := by
  rw [mathlibEulerChar4_eq_two_add_b2]
  omega

/-- On a closed simply connected topological four-manifold, `H₂(X; ℤ) = 0` in Mathlib singular
homology is equivalent to `H₂(X; ℚ) = 0` in Mathlib singular homology. -/
theorem isZero_singularHomology_two_int_iff_rat :
    Limits.IsZero (singularHomology ℤ X 2) ↔ Limits.IsZero (singularHomology ℚ X 2) := by
  rw [isZero_singularHomology_iff, isZero_singularHomology_iff]
  exact ⟨fun hz ↦ AugmentedComplex.vanishes_iff.mp
      ((integral_H2_vanishes_iff_rational euclideanAtlas).mp
        (AugmentedComplex.vanishes_iff.mpr hz)),
    H2_of_rational⟩

/-- **Exact bridge between augmented Euler characteristic and Mathlib Euler characteristic**:
on a closed simply connected topological four-manifold, `HasEulerCharacteristic ℚ X e` holds
if and only if `H₂(X; ℚ)` is finite-dimensional and `mathlibEulerChar4 X = e`. -/
theorem hasEulerCharacteristic_iff_mathlibEulerChar4 (e : ℤ) :
    HasEulerCharacteristic ℚ X e ↔
      Module.Finite ℚ (singularHomology ℚ X 2) ∧ mathlibEulerChar4 X = e := by
  have hb2eq :
      Module.finrank ℚ (singularHomology ℚ X 2) =
        Module.finrank ℚ ((chain ℚ X).H 3) :=
    (singularHomologyEquiv ℚ X 2).finrank_eq
  constructor
  · intro he
    have hfin3 : FiniteDimensional ℚ ((chain ℚ X).H 3) := he.finite 3
    refine ⟨(MathlibChainComparisonPackage.finite_singularHomology_iff ℚ X 2).mpr hfin3, ?_⟩
    rw [mathlibEulerChar4_eq_two_add_b2, hb2eq]
    exact (euler_eq_two_add_b2_of_simplyConnected_fourManifold euclideanAtlas he).symm
  · rintro ⟨hfin2, hχ⟩
    have hfin3 : FiniteDimensional ℚ ((chain ℚ X).H 3) :=
      (MathlibChainComparisonPackage.finite_singularHomology_iff ℚ X 2).mp hfin2
    have hfin : ∀ n : ℕ, FiniteDimensional ℚ ((chain ℚ X).H n) := by
      intro n
      by_cases h5 : n = 5
      · subst h5
        exact Module.Finite.equiv
          (Nonempty.some (top_homology_rank_one (k := ℚ) euclideanAtlas (by omega))).symm
      · rcases lt_or_gt_of_ne h5 with hlt | hgt
        · interval_cases n
          · have : Subsingleton ((chain ℚ X).H 0) :=
              AugmentedComplex.vanishes_iff.mp Suspension.vanishes_augmentation_of_nonempty
            infer_instance
          · have : Subsingleton ((chain ℚ X).H 1) :=
              AugmentedComplex.vanishes_iff.mp Paths.vanishes_reduced_zero
            infer_instance
          · have : Subsingleton ((chain ℚ X).H 2) :=
              AugmentedComplex.vanishes_iff.mp Paths.vanishes_first_homology
            infer_instance
          · exact hfin3
          · have : Subsingleton ((chain ℚ X).H 4) :=
              AugmentedComplex.vanishes_iff.mp
                (vanishes_below_top_degree euclideanAtlas (by omega))
            infer_instance
        · have : Subsingleton ((chain ℚ X).H n) :=
            AugmentedComplex.vanishes_iff.mp (vanishes_above_dimension euclideanAtlas hgt)
          infer_instance
    have hchar := AugmentedComplex.HasEulerCharacteristic.of_vanishing_above (n := 5)
      (fun i hi ↦ vanishes_above_dimension euclideanAtlas (by omega)) hfin
    have hsum : (chain ℚ X).partialEulerSum 5 = 1 - e := by
      rw [partialEulerSum_five_fourManifold euclideanAtlas, ← hb2eq]
      rw [mathlibEulerChar4_eq_two_add_b2] at hχ
      omega
    simpa [HasEulerCharacteristic, hsum] using hchar

/-- On any closed smooth simply connected four-manifold, `HasEulerCharacteristic ℚ X
(mathlibEulerChar4 X)` holds unconditionally via `Finiteness.finiteHomology_of_manifold`. -/
theorem hasEulerCharacteristic_mathlibEulerChar4_of_smooth [IsManifold (𝓡 4) ∞ X] :
    HasEulerCharacteristic ℚ X (mathlibEulerChar4 X) := by
  refine (hasEulerCharacteristic_iff_mathlibEulerChar4 (mathlibEulerChar4 X)).mpr ⟨?_, rfl⟩
  exact finite_singularHomology_succ_of_manifold (𝓡 4) X 1

/-- Complete Mathlib singular homology profile of a homotopy four-sphere. -/
structure MathlibHomologySphereProfile (X : Type) [TopologicalSpace X] : Prop where
  /-- `dim_ℚ H₀(X; ℚ) = 1`. -/
  finrank_zero : Module.finrank ℚ (singularHomology ℚ X 0) = 1
  /-- `H₁(X; R) = 0` for every commutative ring `R`. -/
  isZero_one : ∀ (R : Type) [CommRing R], Limits.IsZero (singularHomology R X 1)
  /-- `H₂(X; ℤ) = 0`. -/
  isZero_two_int : Limits.IsZero (singularHomology ℤ X 2)
  /-- `H₂(X; ℚ) = 0`. -/
  isZero_two_rat : Limits.IsZero (singularHomology ℚ X 2)
  /-- `H₃(X; R) = 0` for every commutative ring `R`. -/
  isZero_three : ∀ (R : Type) [CommRing R], Limits.IsZero (singularHomology R X 3)
  /-- `dim_ℚ H₄(X; ℚ) = 1`. -/
  finrank_four : Module.finrank ℚ (singularHomology ℚ X 4) = 1
  /-- `H_i(X; R) = 0` for all `i > 4` and every commutative ring `R`. -/
  isZero_above :
    ∀ (R : Type) [CommRing R] (i : ℕ), 4 < i → Limits.IsZero (singularHomology R X i)
  /-- The Mathlib alternating Betti sum through degree four equals `2`. -/
  mathlibEuler_eq_two : mathlibEulerChar4 X = 2

/-- Construct `MathlibHomologySphereProfile` from `Limits.IsZero (singularHomology ℤ X 2)`. -/
theorem MathlibHomologySphereProfile.ofIsZeroTwoInt
    (h₂ : Limits.IsZero (singularHomology ℤ X 2)) :
    MathlibHomologySphereProfile X :=
  have h2Q : Limits.IsZero (singularHomology ℚ X 2) :=
    isZero_singularHomology_two_int_iff_rat.mp h₂
  have hb2 : Module.finrank ℚ (singularHomology ℚ X 2) = 0 := by
    have := ModuleCat.isZero_iff_subsingleton.mp h2Q
    exact Module.finrank_zero_of_subsingleton
  { finrank_zero := finrank_singularHomology_zero
    isZero_one := fun R _ ↦ isZero_singularHomology_one R X
    isZero_two_int := h₂
    isZero_two_rat := h2Q
    isZero_three := fun R _ ↦ isZero_singularHomology_three R
    finrank_four := finrank_singularHomology_four
    isZero_above := fun R _ i hi ↦ isZero_singularHomology_of_gt R i hi
    mathlibEuler_eq_two := by rw [mathlibEulerChar4_eq_two_add_b2, hb2]; rfl }

/-- Construct `MathlibHomologySphereProfile` from `Limits.IsZero (singularHomology ℚ X 2)`. -/
theorem MathlibHomologySphereProfile.ofIsZeroTwoRat
    (h₂ : Limits.IsZero (singularHomology ℚ X 2)) :
    MathlibHomologySphereProfile X :=
  MathlibHomologySphereProfile.ofIsZeroTwoInt
    (isZero_singularHomology_two_int_iff_rat.mpr h₂)

/-- Construct `MathlibHomologySphereProfile` from finiteness of `H₂(X; ℚ)` and
`mathlibEulerChar4 X = 2`. -/
theorem MathlibHomologySphereProfile.ofMathlibEulerTwo
    (hfin : Module.Finite ℚ (singularHomology ℚ X 2)) (hχ : mathlibEulerChar4 X = 2) :
    MathlibHomologySphereProfile X :=
  MathlibHomologySphereProfile.ofIsZeroTwoInt
    (isZero_singularHomology_two_of_euler hfin hχ)

/-- Construct `MathlibHomologySphereProfile` from `HasEulerCharacteristic ℚ X 2`. -/
theorem MathlibHomologySphereProfile.ofAugmentedEulerTwo (e : HasEulerCharacteristic ℚ X 2) :
    MathlibHomologySphereProfile X :=
  let ⟨hfin, hχ⟩ := (hasEulerCharacteristic_iff_mathlibEulerChar4 2).mp e
  MathlibHomologySphereProfile.ofMathlibEulerTwo hfin hχ

/-- Mathlib Euler-two recognition for closed simply connected topological four-manifolds with
finite-dimensional `H₂(X; ℚ)`. -/
theorem homotopyEquiv_sphere_of_mathlibEuler_two
    (hfin : Module.Finite ℚ (singularHomology ℚ X 2)) (hχ : mathlibEulerChar4 X = 2) :
    Nonempty (ContinuousMap.HomotopyEquiv X S4) :=
  homotopyEquiv_sphere_of_isZero_singularHomology_two
    (isZero_singularHomology_two_of_euler hfin hχ)

/-- Smooth Mathlib Euler-two recognition: for a closed smooth simply connected four-manifold,
finiteness of `H₂(X; ℚ)` is automatic (`Finiteness`), so `mathlibEulerChar4 X = 2` alone
implies `X ≃ₕ S⁴`. -/
theorem homotopyEquiv_sphere_of_smooth_mathlibEuler_two [IsManifold (𝓡 4) ∞ X]
    (hχ : mathlibEulerChar4 X = 2) :
    Nonempty (ContinuousMap.HomotopyEquiv X S4) :=
  homotopyEquiv_sphere_of_mathlibEuler_two
    (finite_singularHomology_succ_of_manifold (𝓡 4) X 1) hχ

end MathlibFourManifoldBridge

end MathlibBridge

/-!
## Section 5: Master Unifying Recognition Assembly & Eight-Way Equivalence
-/

section MasterAssembly

/-- Master unifying assembly connecting all four packages (local orientations & top-degree
duality, puncture acyclicity & exterior collapse, Euler-two recognition, and Mathlib singular
homology bridge) for a closed simply connected topological four-manifold homotopy equivalent
to `S⁴`. -/
structure RecognitionAssembly (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [CompactSpace X] [T2Space X]
    [SimplyConnectedSpace X] where
  /-- Package 1: local orientations, top-degree duality, and integral homology sphere data. -/
  homologySpherePackage : IntegralHomologySpherePackage X
  /-- Package 2: punctured-manifold acyclicity and ball-chart exterior collapse. -/
  punctureCollapse : PunctureCollapsePackage X
  /-- Package 3a: collapse quotient map and homotopy equivalence with `S⁴`. -/
  collapseRecognition : CollapseRecognitionPackage X
  /-- Package 3b: one-stop Euler-characteristic recognition package. -/
  eulerRecognition : EulerRecognitionPackage X
  /-- Package 4a: integral chain and homology comparison with Mathlib. -/
  mathlibComparisonInt : MathlibChainComparisonPackage ℤ X
  /-- Package 4b: rational chain and homology comparison with Mathlib. -/
  mathlibComparisonRat : MathlibChainComparisonPackage ℚ X
  /-- Package 4c: complete Mathlib singular homology sphere profile. -/
  mathlibProfile : MathlibHomologySphereProfile X
  /-- Conclusion: homotopy equivalence `X ≃ₕ S⁴`. -/
  homotopyEquiv_S4 : Nonempty (ContinuousMap.HomotopyEquiv X S4)

namespace RecognitionAssembly

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [CompactSpace X] [T2Space X] [SimplyConnectedSpace X]

/-- Construct the full `RecognitionAssembly` from `HasEulerCharacteristic ℚ X 2`. -/
def ofAugmentedEulerTwo (e : HasEulerCharacteristic ℚ X 2) :
    RecognitionAssembly X :=
  let er := EulerRecognitionPackage.ofEulerTwo e
  { homologySpherePackage := IntegralHomologySpherePackage.ofEulerTwo euclideanAtlas e
    punctureCollapse := er.punctureCollapse
    collapseRecognition := er.collapseRecognition
    eulerRecognition := er
    mathlibComparisonInt := MathlibChainComparisonPackage.mkDefault ℤ X
    mathlibComparisonRat := MathlibChainComparisonPackage.mkDefault ℚ X
    mathlibProfile := MathlibHomologySphereProfile.ofAugmentedEulerTwo e
    homotopyEquiv_S4 := er.homotopyEquiv_S4 }

/-- Construct the full `RecognitionAssembly` from finiteness of `H₂(X; ℚ)` and
`mathlibEulerChar4 X = 2`. -/
def ofMathlibEulerTwo (hfin : Module.Finite ℚ (singularHomology ℚ X 2))
    (hχ : mathlibEulerChar4 X = 2) :
    RecognitionAssembly X :=
  ofAugmentedEulerTwo ((hasEulerCharacteristic_iff_mathlibEulerChar4 2).mpr ⟨hfin, hχ⟩)

/-- Construct the full `RecognitionAssembly` on a closed smooth simply connected
four-manifold from `mathlibEulerChar4 X = 2` alone. -/
def ofSmoothMathlibEulerTwo [IsManifold (𝓡 4) ∞ X] (hχ : mathlibEulerChar4 X = 2) :
    RecognitionAssembly X :=
  ofMathlibEulerTwo (finite_singularHomology_succ_of_manifold (𝓡 4) X 1) hχ

/-- Construct the full `RecognitionAssembly` from vanishing library `H₂(X; ℤ)`. -/
def ofIntegralH2 (h₂ : Subsingleton (SingularChains.Homology ℤ X 2)) :
    RecognitionAssembly X :=
  ofAugmentedEulerTwo (EulerRecognitionPackage.ofIntegralH2 h₂).euler_two

/-- Construct the full `RecognitionAssembly` from vanishing library `H₂(X; ℚ)`. -/
def ofRationalH2 (h₂ : Subsingleton (SingularChains.Homology ℚ X 2)) :
    RecognitionAssembly X :=
  ofAugmentedEulerTwo (EulerRecognitionPackage.ofRationalH2 h₂).euler_two

/-- Construct the full `RecognitionAssembly` from vanishing Mathlib `H₂(X; ℤ)`. -/
def ofMathlibIsZeroTwoInt (h₂ : Limits.IsZero (singularHomology ℤ X 2)) :
    RecognitionAssembly X :=
  ofIntegralH2 ((isZero_singularHomology_iff ℤ X 2).mp h₂)

/-- Construct the full `RecognitionAssembly` from vanishing Mathlib `H₂(X; ℚ)`. -/
def ofMathlibIsZeroTwoRat (h₂ : Limits.IsZero (singularHomology ℚ X 2)) :
    RecognitionAssembly X :=
  ofRationalH2 ((isZero_singularHomology_iff ℚ X 2).mp h₂)

/-- Construct the full `RecognitionAssembly` from a homotopy equivalence `X ≃ₕ S⁴`. -/
def ofHomotopyEquivS4 (he : Nonempty (ContinuousMap.HomotopyEquiv X S4)) :
    RecognitionAssembly X :=
  ofAugmentedEulerTwo (hasEulerCharacteristic_two_of_homotopyEquiv_S4 ℚ he)

/-- Construct the full `RecognitionAssembly` from `FourManifold.IntegralHomologySphere X`. -/
def ofIntegralHomologySphere (hs : IntegralHomologySphere X) :
    RecognitionAssembly X :=
  ofIntegralH2 (hs.vanishes 2 (by decide) (by decide))

end RecognitionAssembly

section MasterEquivalences

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [CompactSpace X] [T2Space X] [SimplyConnectedSpace X]

/-- **Master eight-way homotopy four-sphere recognition theorem**: for any closed simply
connected topological four-manifold `X`, homotopy equivalence with `S⁴`, augmented Euler
characteristic two, finite Mathlib Euler characteristic two, vanishing integral or rational
`H₂` in either singular homology model, and `IntegralHomologySphere X` are all equivalent. -/
theorem homotopy_four_sphere_tfae :
    List.TFAE
      [ Nonempty (ContinuousMap.HomotopyEquiv X S4),
        HasEulerCharacteristic ℚ X 2,
        Module.Finite ℚ (singularHomology ℚ X 2) ∧ mathlibEulerChar4 X = 2,
        Subsingleton (SingularChains.Homology ℤ X 2),
        Subsingleton (SingularChains.Homology ℚ X 2),
        Limits.IsZero (singularHomology ℤ X 2),
        Limits.IsZero (singularHomology ℚ X 2),
        IntegralHomologySphere X ] := by
  tfae_have 1 ↔ 2 := homotopyEquiv_S4_iff_euler_two
  tfae_have 2 ↔ 3 := hasEulerCharacteristic_iff_mathlibEulerChar4 2
  tfae_have 1 ↔ 4 := homotopyEquiv_S4_iff_integral_H2
  tfae_have 1 ↔ 5 := homotopyEquiv_S4_iff_rational_H2
  tfae_have 6 ↔ 4 := isZero_singularHomology_iff ℤ X 2
  tfae_have 7 ↔ 5 := isZero_singularHomology_iff ℚ X 2
  tfae_have 1 ↔ 8 := homotopyEquiv_S4_iff_integralHomologySphere
  tfae_finish

/-- **Smooth master eight-way homotopy four-sphere recognition theorem**: when `X` carries a
smooth four-manifold structure `[IsManifold (𝓡 4) ∞ X]`, finiteness of `H₂(X; ℚ)` is
automatic, so `mathlibEulerChar4 X = 2` alone is equivalent to all seven other criteria. -/
theorem smooth_homotopy_four_sphere_tfae [IsManifold (𝓡 4) ∞ X] :
    List.TFAE
      [ Nonempty (ContinuousMap.HomotopyEquiv X S4),
        HasEulerCharacteristic ℚ X 2,
        mathlibEulerChar4 X = 2,
        Subsingleton (SingularChains.Homology ℤ X 2),
        Subsingleton (SingularChains.Homology ℚ X 2),
        Limits.IsZero (singularHomology ℤ X 2),
        Limits.IsZero (singularHomology ℚ X 2),
        IntegralHomologySphere X ] := by
  have hfin : Module.Finite ℚ (singularHomology ℚ X 2) :=
    finite_singularHomology_succ_of_manifold (𝓡 4) X 1
  tfae_have 1 ↔ 2 := homotopyEquiv_S4_iff_euler_two
  tfae_have 2 ↔ 3 :=
    (hasEulerCharacteristic_iff_mathlibEulerChar4 2).trans (and_iff_right hfin)
  tfae_have 1 ↔ 4 := homotopyEquiv_S4_iff_integral_H2
  tfae_have 1 ↔ 5 := homotopyEquiv_S4_iff_rational_H2
  tfae_have 6 ↔ 4 := isZero_singularHomology_iff ℤ X 2
  tfae_have 7 ↔ 5 := isZero_singularHomology_iff ℚ X 2
  tfae_have 1 ↔ 8 := homotopyEquiv_S4_iff_integralHomologySphere
  tfae_finish

/-- Existence of a full `RecognitionAssembly X` is equivalent to
`Nonempty (ContinuousMap.HomotopyEquiv X S4)`. -/
theorem nonempty_assembly_iff_homotopyEquiv_S4 :
    Nonempty (RecognitionAssembly X) ↔
      Nonempty (ContinuousMap.HomotopyEquiv X S4) :=
  ⟨fun ⟨A⟩ ↦ A.homotopyEquiv_S4,
    fun h ↦ ⟨RecognitionAssembly.ofHomotopyEquivS4 h⟩⟩

/-- Existence of a full `RecognitionAssembly` is invariant under homotopy
equivalence between closed simply connected topological four-manifolds. -/
theorem nonempty_assembly_iff_of_homotopyEquiv {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y] [CompactSpace Y] [T2Space Y]
    [SimplyConnectedSpace Y] (f : ContinuousMap.HomotopyEquiv X Y) :
    Nonempty (RecognitionAssembly X) ↔
      Nonempty (RecognitionAssembly Y) := by
  rw [nonempty_assembly_iff_homotopyEquiv_S4, nonempty_assembly_iff_homotopyEquiv_S4]
  exact ⟨fun ⟨e⟩ ↦ ⟨f.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨f.trans e⟩⟩

/-- Existence of a full `RecognitionAssembly` is invariant under homeomorphism
between closed simply connected topological four-manifolds. -/
theorem nonempty_assembly_iff_of_homeomorph {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y] [CompactSpace Y] [T2Space Y]
    [SimplyConnectedSpace Y] (f : X ≃ₜ Y) :
    Nonempty (RecognitionAssembly X) ↔
      Nonempty (RecognitionAssembly Y) :=
  nonempty_assembly_iff_of_homotopyEquiv f.toHomotopyEquiv

end MasterEquivalences

section StandardSphereInstantiation

/-- End-to-end instantiation of the full `RecognitionAssembly` on the standard unit four-sphere
`S⁴`, verifying every package (local orientations, top-degree duality, Euler characteristic two,
puncture acyclicity, ball-chart collapse, and Mathlib singular homology profile) on `S⁴`. -/
def standardS4RecognitionAssembly :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
    letI : SimplyConnectedSpace S4 := simplyConnectedSpace_S4
    RecognitionAssembly S4 := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  letI : SimplyConnectedSpace S4 := simplyConnectedSpace_S4
  exact RecognitionAssembly.ofAugmentedEulerTwo (hasEulerCharacteristic_S4 ℚ)

/-- The Mathlib alternating rational Betti sum of `S⁴` through degree four equals `2`. -/
theorem mathlibEulerChar4_S4 : mathlibEulerChar4 S4 = 2 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  let : SimplyConnectedSpace S4 := simplyConnectedSpace_S4
  exact standardS4RecognitionAssembly.mathlibProfile.mathlibEuler_eq_two

/-- The second integral Mathlib singular homology of `S⁴` vanishes. -/
theorem isZero_singularHomology_S4_two : Limits.IsZero (singularHomology ℤ S4 2) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  let : SimplyConnectedSpace S4 := simplyConnectedSpace_S4
  exact standardS4RecognitionAssembly.mathlibProfile.isZero_two_int

end StandardSphereInstantiation

end MasterAssembly

end ExoticS4.Paper.HomotopySphere.HomotopySphereRecognitionAssembly
