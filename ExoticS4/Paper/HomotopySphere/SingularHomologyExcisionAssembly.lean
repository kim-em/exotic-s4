/-
Singular homology, homotopy invariance, barycentric subdivision, excision, and Mayer–Vietoris
assembly bridging all fifteen leaf modules of `ExoticS4/Lib/HomotopySphere/SingularChains/`:
`Complex`, `Singular`, `Subcomplex`, `Support`, `Restriction`, `Cone`, `UniversalChains`,
`Prism`, `LowDegrees`, `Diameter`, `Subdivision`, `ExactSequence`, `Excision`, `MayerVietoris`,
and `RelativeHomology`.
-/
module

public import ExoticS4.Lib.HomotopySphere.SingularChains.Complex
public import ExoticS4.Lib.HomotopySphere.SingularChains.Cone
public import ExoticS4.Lib.HomotopySphere.SingularChains.Diameter
public import ExoticS4.Lib.HomotopySphere.SingularChains.ExactSequence
public import ExoticS4.Lib.HomotopySphere.SingularChains.Excision
public import ExoticS4.Lib.HomotopySphere.SingularChains.LowDegrees
public import ExoticS4.Lib.HomotopySphere.SingularChains.MayerVietoris
public import ExoticS4.Lib.HomotopySphere.SingularChains.Prism
public import ExoticS4.Lib.HomotopySphere.SingularChains.RelativeHomology
public import ExoticS4.Lib.HomotopySphere.SingularChains.Restriction
public import ExoticS4.Lib.HomotopySphere.SingularChains.Singular
public import ExoticS4.Lib.HomotopySphere.SingularChains.Subcomplex
public import ExoticS4.Lib.HomotopySphere.SingularChains.Subdivision
public import ExoticS4.Lib.HomotopySphere.SingularChains.Support
public import ExoticS4.Lib.HomotopySphere.SingularChains.UniversalChains

/-!
# Singular Homology & Excision Assembly

This paper-layer module assembles and unifies all fifteen leaf modules under
`ExoticS4/Lib/HomotopySphere/SingularChains/`, providing the complete singular homology theory
used throughout the smooth four-dimensional Poincaré conjecture formalization:

1. **Singular Chain Functor, Subcomplexes & Support Carriers** (`Singular`, `Complex`,
   `Subcomplex`, `Support`, `Restriction`):
   establishes chain-homotopy equivalence calculus (`homotopyRefl`, `homotopySymm`,
   `homotopyTrans`, left/right whiskering, `isQuasiIso_of_homotopyEquiv`), the short exact
   sequence of a subcomplex triple `A ≤ B ≤ C`, support-set containment calculus, empty/full
   relative homology identifications, and bundles them in `SingularChainFunctorSubcomplexPackage`.
2. **Homotopy Invariance, Contractibility & Low-Degree Homology** (`Cone`, `Prism`, `LowDegrees`,
   `UniversalChains`):
   packages the acyclic-model chain homotopy framework (`UniversalFaces.Evaluation`), constructs
   the explicit cone chain homotopy to the point-projection chain map (`coneHomotopy`), proves
   absolute and relative homotopy-equivalence quasi-isomorphisms (`via_he`, pair homotopy
   equivalences), develops the degree-one loop Hurewicz homomorphism (`loopClass_trans`,
   `loopClass_eq_of_homotopic`, `loopClass_symm`, `loopClass_natural`), and bundles them in
   `HomotopyInvarianceContractibilityPackage`.
3. **Barycentric Subdivision & Exponential Mesh Decay** (`Diameter`, `Subdivision`,
   `UniversalChains`):
   packages barycentric cone contraction (`dist_to_barycenter_le`, `diameterLE_cone`), upgrades
   iterated barycentric subdivision to a natural chain map (`iterateChainMap`) with explicit
   support-preserving chain homotopies to the identity in both absolute and relative settings
   (`idHomotopyIterate`, `relativeIdHomotopyIterate`), proves exponential mesh decay to zero,
   and bundles them in `BarycentricSubdivisionMeshPackage`.
4. **Long Exact Sequences, Excision & Mayer–Vietoris** (`ExactSequence`, `RelativeHomology`,
   `Excision`, `MayerVietoris`):
   assembles the topological pair long exact sequence with natural connecting maps
   (`pairConnectingMap_natural`), derives open-cover and closed-in-open classical excision
   isomorphisms (`openCoverExcisionEquiv`, `classicalExcisionEquiv`), constructs the full
   topological Mayer–Vietoris long exact sequence (`mvInMap`, `mvOutMap`, `mvConnectingMap`)
   for any binary open cover `U ∪ V = univ` together with its contractible-cover suspension
   isomorphism and disjoint-union splitting, and bundles them in
   `ExactSequenceExcisionMayerVietorisPackage`.
5. **Master Unifying Assembly & Cross-Package Theorems**:
   combines all four packages into `SingularHomologyExcisionMasterAssembly`, establishing
   subdivision–excision coherence, homotopy transport, contractible-cover suspension and
   acyclicity synthesis, disjoint-cover splitting, and an Eilenberg–Steenrod axiom verification
   summary structure.
-/

@[expose] public noncomputable section

namespace ExoticS4.Paper.HomotopySphere.SingularHomologyExcisionAssembly

open Set Function Filter Topology Metric unitInterval
open OAI OAI.AlgebraicTopology OAI.AlgebraicTopology.SingularChains
open OAI.AlgebraicTopology.SingularChains.Chains

/-!
## Section 1: Singular Chain Functor, Subcomplexes & Support Carriers
-/

section FunctorAndSubcomplex

section ChainComplexCalculus

variable {R : Type*} [CommRing R]
variable {A B C D : ChainComplex R}

/-- Composition of chain maps is associative. -/
theorem chainMap_comp_assoc (f : ChainMap A B) (g : ChainMap B C) (h : ChainMap C D) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ChainMap.ext rfl

/-- Left identity law for chain map composition. -/
theorem chainMap_id_comp (f : ChainMap A B) : (ChainMap.id B).comp f = f :=
  ChainMap.ext rfl

/-- Right identity law for chain map composition. -/
theorem chainMap_comp_id (f : ChainMap A B) : f.comp (ChainMap.id A) = f :=
  ChainMap.ext rfl

/-- The identity chain map is a quasi-isomorphism. -/
theorem chainMap_isQuasiIso_id (A : ChainComplex R) : (ChainMap.id A).IsQuasiIso := by
  intro n
  rw [ChainMap.homologyMap_id]
  exact bijective_id

/-- Functoriality of `homologyEquiv` on compositions of quasi-isomorphisms. -/
theorem chainMap_homologyEquiv_comp {f : ChainMap A B} {g : ChainMap B C}
    (hf : f.IsQuasiIso) (hg : g.IsQuasiIso) (n : ℕ) :
    (g.comp f).homologyEquiv (ChainMap.comp_quasi g f hf hg) n =
      (f.homologyEquiv hf n).trans (g.homologyEquiv hg n) := by
  ext x
  change (g.comp f).homologyMap n x = g.homologyMap n (f.homologyMap n x)
  rw [ChainMap.homologyMap_comp]
  rfl

/-- Reflexivity of chain homotopy. -/
def homotopyRefl (f : ChainMap A B) : f.Homotopy f where
  h _ := 0
  zero x := by simp
  suc _ x := by simp

/-- Symmetry of chain homotopy. -/
def homotopySymm {f g : ChainMap A B} (H : f.Homotopy g) : g.Homotopy f where
  h n := -H.h n
  zero x := by
    change g.f 0 x - f.f 0 x = B.d 0 (-(H.h 0 x))
    rw [map_neg, ← H.zero x, neg_sub]
  suc n x := by
    change g.f (n + 1) x - f.f (n + 1) x = B.d (n + 1) (-(H.h (n + 1) x)) + -(H.h n (A.d n x))
    rw [map_neg, ← neg_add, ← H.suc n x, neg_sub]

/-- Transitivity of chain homotopy. -/
def homotopyTrans {f g k : ChainMap A B} (H₁ : f.Homotopy g) (H₂ : g.Homotopy k) :
    f.Homotopy k where
  h n := H₁.h n + H₂.h n
  zero x := by
    change f.f 0 x - k.f 0 x = B.d 0 (H₁.h 0 x + H₂.h 0 x)
    rw [map_add, ← H₁.zero x, ← H₂.zero x]
    abel
  suc n x := by
    change f.f (n + 1) x - k.f (n + 1) x =
      B.d (n + 1) (H₁.h (n + 1) x + H₂.h (n + 1) x) + (H₁.h n (A.d n x) + H₂.h n (A.d n x))
    rw [map_add]
    have h1 := H₁.suc n x
    have h2 := H₂.suc n x
    calc
      f.f (n + 1) x - k.f (n + 1) x =
          (f.f (n + 1) x - g.f (n + 1) x) + (g.f (n + 1) x - k.f (n + 1) x) := by abel
      _ = (B.d (n + 1) (H₁.h (n + 1) x) + H₁.h n (A.d n x)) +
            (B.d (n + 1) (H₂.h (n + 1) x) + H₂.h n (A.d n x)) := by rw [h1, h2]
      _ = B.d (n + 1) (H₁.h (n + 1) x) + B.d (n + 1) (H₂.h (n + 1) x) +
            (H₁.h n (A.d n x) + H₂.h n (A.d n x)) := by abel

/-- Left whiskering of a chain homotopy by a chain map. -/
def homotopyCompLeft (g : ChainMap B C) {f₁ f₂ : ChainMap A B} (H : f₁.Homotopy f₂) :
    (g.comp f₁).Homotopy (g.comp f₂) where
  h n := (g.f (n + 1)).comp (H.h n)
  zero x := by
    change g.f 0 (f₁.f 0 x) - g.f 0 (f₂.f 0 x) = C.d 0 (g.f 1 (H.h 0 x))
    rw [← map_sub, H.zero x, g.comm 0 (H.h 0 x)]
  suc n x := by
    change g.f (n + 1) (f₁.f (n + 1) x) - g.f (n + 1) (f₂.f (n + 1) x) =
      C.d (n + 1) (g.f (n + 2) (H.h (n + 1) x)) + g.f (n + 1) (H.h n (A.d n x))
    rw [← map_sub, H.suc n x, map_add, g.comm (n + 1) (H.h (n + 1) x)]

/-- Right whiskering of a chain homotopy by a chain map. -/
def homotopyCompRight {f₁ f₂ : ChainMap B C} (H : f₁.Homotopy f₂) (g : ChainMap A B) :
    (f₁.comp g).Homotopy (f₂.comp g) where
  h n := (H.h n).comp (g.f n)
  zero x := H.zero (g.f 0 x)
  suc n x := by
    change f₁.f (n + 1) (g.f (n + 1) x) - f₂.f (n + 1) (g.f (n + 1) x) =
      C.d (n + 1) (H.h (n + 1) (g.f (n + 1) x)) + H.h n (g.f n (A.d n x))
    rw [H.suc n (g.f (n + 1) x), g.comm n x]

/-- Quasi-isomorphisms are invariant under chain homotopy. -/
theorem isQuasiIso_of_homotopy {f g : ChainMap A B} (H : f.Homotopy g) (hf : f.IsQuasiIso) :
    g.IsQuasiIso := by
  intro n
  rw [← ChainMap.homologous f g H n]
  exact hf n

/-- A chain homotopy equivalence is a quasi-isomorphism. -/
theorem isQuasiIso_of_homotopyEquiv (f : ChainMap A B) (g : ChainMap B A)
    (hL : (g.comp f).Homotopy (ChainMap.id A)) (hR : (f.comp g).Homotopy (ChainMap.id B)) :
    f.IsQuasiIso := by
  intro n
  have hl : (g.homologyMap n).comp (f.homologyMap n) = LinearMap.id := by
    rw [← ChainMap.homologyMap_comp, ChainMap.homologous _ _ hL n, ChainMap.homologyMap_id]
  have hr : (f.homologyMap n).comp (g.homologyMap n) = LinearMap.id := by
    rw [← ChainMap.homologyMap_comp, ChainMap.homologous _ _ hR n, ChainMap.homologyMap_id]
  exact ⟨LeftInverse.injective (g := g.homologyMap n) (fun x ↦ DFunLike.congr_fun hl x),
    RightInverse.surjective (g := g.homologyMap n) (fun x ↦ DFunLike.congr_fun hr x)⟩

/-- On homology, a chain homotopy inverse is the inverse of `homologyEquiv`. -/
theorem homologyEquiv_symm_of_homotopyEquiv (f : ChainMap A B) (g : ChainMap B A)
    (hL : (g.comp f).Homotopy (ChainMap.id A)) (hR : (f.comp g).Homotopy (ChainMap.id B)) (n : ℕ) :
    (f.homologyEquiv (isQuasiIso_of_homotopyEquiv f g hL hR) n).symm.toLinearMap =
      g.homologyMap n := by
  apply LinearMap.ext
  intro y
  apply (f.homologyEquiv (isQuasiIso_of_homotopyEquiv f g hL hR) n).injective
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  change y = f.homologyMap n (g.homologyMap n y)
  have hr : (f.homologyMap n).comp (g.homologyMap n) = LinearMap.id := by
    rw [← ChainMap.homologyMap_comp, ChainMap.homologous _ _ hR n, ChainMap.homologyMap_id]
  exact (DFunLike.congr_fun hr y).symm

end ChainComplexCalculus

section SubcomplexTriples

variable {R : Type*} [CommRing R] {C : ChainComplex R}

/-- Reflexivity of subcomplex inclusion maps. -/
theorem subcomplex_inclusionOfLE_refl (A : Subcomplex C) :
    Subcomplex.inclusionOfLE (le_refl A) = ChainMap.id A.complex := by
  apply ChainMap.ext
  funext n
  ext x
  rfl

/-- Composition of subcomplex inclusion maps. -/
theorem subcomplex_inclusionOfLE_comp {A B D : Subcomplex C} (h₁ : A ≤ B) (h₂ : B ≤ D) :
    Subcomplex.inclusionOfLE (h₁.trans h₂) =
      (Subcomplex.inclusionOfLE h₂).comp (Subcomplex.inclusionOfLE h₁) :=
  ChainMap.ext rfl

/-- Reflexivity of quotient extension maps. -/
theorem subcomplex_extend_refl (A : Subcomplex C) :
    Subcomplex.extend (le_refl A) = ChainMap.id A.quotientComplex := by
  apply ChainMap.ext
  funext n
  apply LinearMap.ext
  intro x
  obtain ⟨u, rfl⟩ := A.shortExact.sur n x
  rfl

/-- Composition of quotient extension maps. -/
theorem subcomplex_extend_comp {A B D : Subcomplex C} (h₁ : A ≤ B) (h₂ : B ≤ D) :
    Subcomplex.extend (h₁.trans h₂) =
      (Subcomplex.extend h₂).comp (Subcomplex.extend h₁) := by
  apply ChainMap.ext
  funext n
  apply LinearMap.ext
  intro x
  obtain ⟨u, rfl⟩ := A.shortExact.sur n x
  rfl

/-- Pullback of a smaller subcomplex `A ≤ B` inside `B.complex`. -/
def pullbackSubcomplex {A B : Subcomplex C} (_h : A ≤ B) : Subcomplex B.complex where
  scope n := (A.scope n).comap (B.scope n).subtype
  domain _ _ hx := A.domain hx

/-- Canonical inclusion `(B / A) ↪ (C / A)` for nested subcomplexes `A ≤ B ≤ C`. -/
def tripleInclusion {A B : Subcomplex C} (h : A ≤ B) :
    ChainMap (pullbackSubcomplex h).quotientComplex A.quotientComplex where
  f n := ((pullbackSubcomplex h).scope n).mapQ (A.scope n) (B.scope n).subtype (fun _ hx ↦ hx)
  comm n x := by
    obtain ⟨u, rfl⟩ := (pullbackSubcomplex h).shortExact.sur (n + 1) x
    rfl

/-- **Short exact sequence of a subcomplex triple** `0 → B/A → C/A → C/B → 0` for `A ≤ B ≤ C`. -/
theorem shortExact_triple {A B : Subcomplex C} (h : A ≤ B) :
    ShortExact (tripleInclusion h) (Subcomplex.extend h) where
  inj n x y hxy := by
    obtain ⟨u, rfl⟩ := (pullbackSubcomplex h).shortExact.sur n x
    obtain ⟨v, rfl⟩ := (pullbackSubcomplex h).shortExact.sur n y
    change (A.scope n).mkQ u.val = (A.scope n).mkQ v.val at hxy
    have huv : u.val - v.val ∈ A.scope n := (Submodule.Quotient.eq _).mp hxy
    exact (Submodule.Quotient.eq _).mpr huv
  sur n z := by
    obtain ⟨c, rfl⟩ := B.shortExact.sur n z
    exact ⟨A.quotientMap.f n c, rfl⟩
  exactD n z := by
    obtain ⟨c, rfl⟩ := A.shortExact.sur n z
    constructor
    · intro hz
      have hc : c ∈ B.scope n := B.quotient_eq_zero_iff.mp hz
      exact ⟨(pullbackSubcomplex h).quotientMap.f n ⟨c, hc⟩, rfl⟩
    · rintro ⟨w, hw⟩
      obtain ⟨u, rfl⟩ := (pullbackSubcomplex h).shortExact.sur n w
      rw [← hw]
      change (B.scope n).mkQ u.val = 0
      exact B.quotient_eq_zero_iff.mpr u.property

/-- A chain map of pairs `(C, A) → (D, F)` commutes with both subcomplex inclusions and quotient
projections, and induces a quasi-isomorphism on quotients whenever both ambient and subcomplex
components are quasi-isomorphisms. -/
theorem pair_quotient_transition {D : ChainComplex R} {A : Subcomplex C} {F : Subcomplex D}
    {f : ChainMap C D} (w : ∀ n, A.scope n ≤ (F.scope n).comap (f.f n)) :
    F.inclusion.comp (Subcomplex.mapSubcomplex w) = f.comp A.inclusion ∧
      F.quotientMap.comp f = (Subcomplex.quotientChainMap w).comp A.quotientMap ∧
      (f.IsQuasiIso → (Subcomplex.mapSubcomplex w).IsQuasiIso →
        (Subcomplex.quotientChainMap w).IsQuasiIso) :=
  ⟨Subcomplex.first w, Subcomplex.quotient_commutes w, Subcomplex.quasi_tr w⟩

end SubcomplexTriples

section SupportAndSpatialFunctoriality

variable (R : Type*) [CommRing R]
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The support of the zero singular chain is empty. -/
theorem supportSet_zero (n : ℕ) : supportSet (0 : Chains R X n) = ∅ := by
  simp [supportSet]

/-- The support of a generator simplex is contained in its range. -/
theorem supportSet_generator_subset {n : ℕ} (f : SingularSimplex X n) :
    supportSet (generator (R := R) f) ⊆ range f := by
  intro x hx
  simp only [supportSet, mem_iUnion] at hx
  rcases hx with ⟨g, hg, hxg⟩
  have hgf : g = f := Finset.mem_singleton.mp (Finsupp.support_single_subset hg)
  exact hgf ▸ hxg

/-- Over a nontrivial ring, the support of a generator simplex equals its range. -/
theorem supportSet_generator [Nontrivial R] {n : ℕ} (f : SingularSimplex X n) :
    supportSet (generator (R := R) f) = range f := by
  apply subset_antisymm (supportSet_generator_subset R f)
  intro x hx
  simp only [supportSet, mem_iUnion]
  exact ⟨f, by simp [generator], hx⟩

/-- Support is subadditive under addition of chains. -/
theorem supportSet_add_subset {n : ℕ} (x y : Chains R X n) :
    supportSet (x + y) ⊆ supportSet x ∪ supportSet y := by
  intro p hp
  simp only [supportSet, mem_iUnion] at hp
  rcases hp with ⟨f, hf, hpf⟩
  have hne : x f + y f ≠ 0 := by
    simpa [Finsupp.mem_support_iff, Finsupp.add_apply] using hf
  by_cases hfx : x f = 0
  · rw [hfx, zero_add] at hne
    exact Or.inr (mem_iUnion₂.mpr ⟨f, Finsupp.mem_support_iff.mpr hne, hpf⟩)
  · exact Or.inl (mem_iUnion₂.mpr ⟨f, Finsupp.mem_support_iff.mpr hfx, hpf⟩)

/-- Support cannot grow under scalar multiplication. -/
theorem supportSet_smul_subset {n : ℕ} (r : R) (x : Chains R X n) :
    supportSet (r • x) ⊆ supportSet x := by
  intro p hp
  simp only [supportSet, mem_iUnion] at hp
  rcases hp with ⟨f, hf, hpf⟩
  have hne : r * x f ≠ 0 := by
    simpa [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul] using hf
  exact mem_iUnion₂.mpr ⟨f, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne), hpf⟩

/-- Taking the boundary of a singular chain does not enlarge its support set. -/
theorem supportSet_boundary_subset {n : ℕ} (x : Chains R X (n + 1)) :
    supportSet (boundary R n x) ⊆ supportSet x :=
  (mem_supportedIn_iff (boundary R n x)).mp
    ((subcomplexOf R (supportSet x)).domain (mem_supportedIn_support x))

/-- Pushing forward a singular chain maps its support into the image of the support. -/
theorem supportSet_pushforward_subset (f : C(X, Y)) {n : ℕ} (x : Chains R X n) :
    supportSet (pushforward R f n x) ⊆ f '' supportSet x :=
  (mem_supportedIn_iff (pushforward R f n x)).mp
    (pushforward_support R f (mapsTo_image f (supportSet x)) n (mem_supportedIn_support x))

/-- Every chain supported in the empty set is zero. -/
theorem supportedIn_empty_eq_bot (n : ℕ) :
    supportedIn R (∅ : Set X) n = ⊥ := by
  change carrier R (simplicesIn (∅ : Set X) n) = ⊥
  have hempty : simplicesIn (∅ : Set X) n = ∅ :=
    eq_empty_of_forall_notMem (fun f hf ↦ hf (vertex 0))
  rw [hempty, carrier, Finsupp.supported_empty]

/-- The quotient projection `C_*(X) → C_*(X, ∅)` is a quasi-isomorphism. -/
theorem quotientMap_empty_isQuasiIso :
    (subcomplexOf R (∅ : Set X)).quotientMap.IsQuasiIso := by
  apply ChainMap.quasi_of_bij
  intro n
  constructor
  · intro x y hxy
    have hsub : x - y ∈ supportedIn R (∅ : Set X) n :=
      (subcomplexOf R (∅ : Set X)).quotientMap_eq_iff.mp hxy
    rw [supportedIn_empty_eq_bot] at hsub
    exact sub_eq_zero.mp hsub
  · exact (subcomplexOf R (∅ : Set X)).shortExact.sur n

/-- Canonical homology equivalence `H_n(X; R) ≃ₗ[R] H_n(X, ∅; R)`. -/
def homologyEquivRelativeEmpty (n : ℕ) :
    Homology R X n ≃ₗ[R] Rel.relativeHomology R (∅ : Set X) n :=
  (subcomplexOf R (∅ : Set X)).quotientMap.homologyEquiv (quotientMap_empty_isQuasiIso R) n

/-- The relative chain complex of the full pair `(X, univ)` is acyclic in every degree. -/
theorem relativeHomology_univ_subsingleton (n : ℕ) :
    Subsingleton (Rel.relativeHomology R (univ : Set X) n) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := (Rel.relativeComplex R (univ : Set X)).exists_representative n a
  obtain ⟨y, hy, rfl⟩ := (Rel.relativeComplex R (univ : Set X)).exists_representative n b
  obtain ⟨u, rfl⟩ := (subcomplexOf R (univ : Set X)).shortExact.sur n x
  obtain ⟨v, rfl⟩ := (subcomplexOf R (univ : Set X)).shortExact.sur n y
  have hu : (subcomplexOf R (univ : Set X)).quotientMap.f n u = 0 :=
    (subcomplexOf R (univ : Set X)).quotient_eq_zero_iff.mpr (mem_supportedIn_univ u)
  have hv : (subcomplexOf R (univ : Set X)).quotientMap.f n v = 0 :=
    (subcomplexOf R (univ : Set X)).quotient_eq_zero_iff.mpr (mem_supportedIn_univ v)
  rw [ChainComplex.class_eq_iff, hu, hv, sub_self]
  exact Submodule.zero_mem _

/-- The subcomplex inclusion `C_*(univ) ↪ C_*(X)` is a quasi-isomorphism. -/
theorem subcomplexOf_univ_inclusion_isQuasiIso :
    (subcomplexOf R (univ : Set X)).inclusion.IsQuasiIso :=
  ((subcomplexOf R (univ : Set X)).shortExact.quasiIso_iff_acyclic).mpr
    (relativeHomology_univ_subsingleton R)

/-- Naturality of `subspaceHomologyEquiv` under any map of pairs `f : (X, U) → (Y, V)`. -/
theorem subspaceHomologyEquiv_natural (U : Set X) (V : Set Y) (f : C(X, Y)) (h : MapsTo f U V)
    (n : ℕ) (x : Homology R ↥U n) :
    (Subcomplex.mapSubcomplex (A := subcomplexOf R U) (F := subcomplexOf R V)
      (f := inducedMap R f) (pushforward_support R f h)).homologyMap n
        (Rel.subspaceHomologyEquiv R U n x) =
      Rel.subspaceHomologyEquiv R V n
        (Homology.inducedLinearMap R (Rel.restrictMap U V f h) n x) := by
  have hcomm := ChainMap.H_comm (Rel.inclusion_natural R U V f h) n
  exact DFunLike.congr_fun hcomm x

end SupportAndSpatialFunctoriality

/-- **Package 1 (`Singular`, `Complex`, `Subcomplex`, `Support`, `Restriction`)**:
Unified singular chain functor, subcomplex/quotient transition, support carrier, and relative
chain-map package for a topological pair `(X, U)` over a commutative ring `R`. -/
structure SingularChainFunctorSubcomplexPackage.{u, v} (R : Type u) [CommRing R] (X : Type v)
    [TopologicalSpace X] (U : Set X) where
  /-- Boundary squares to zero on the singular chain complex. -/
  boundary_sq : ∀ n (x : Chains R X (n + 2)), boundary R n (boundary R (n + 1) x) = 0
  /-- Identity continuous map induces the identity chain map. -/
  induced_id : inducedMap R (ContinuousMap.id X) = ChainMap.id (singularComplex R X)
  /-- Composition law for singular chain pushforwards on endomorphisms of `X`. -/
  induced_comp : ∀ (f g : C(X, X)),
    inducedMap R (g.comp f) = (inducedMap R g).comp (inducedMap R f)
  /-- Pushforward commutes with the singular boundary operator. -/
  pushforward_comm_boundary : ∀ (f : C(X, X)) n (x : Chains R X (n + 1)),
    pushforward R f n (boundary R n x) = boundary R n (pushforward R f (n + 1) x)
  /-- Short exact sequence `0 → C_*(U) → C_*(X) → C_*(X, U) → 0`. -/
  pair_shortExact : ShortExact (subcomplexOf R U).inclusion (subcomplexOf R U).quotientMap
  /-- The subspace comparison chain map `C_*(↥U) → (subcomplexOf R U).complex` is a quasi-iso. -/
  subspace_quasiIso : (subspaceMap R U).IsQuasiIso
  /-- Canonical homology equivalence `H_n(↥U; R) ≃ₗ[R] (subcomplexOf R U).complex.H n`. -/
  subspaceEquiv : ∀ n, Homology R ↥U n ≃ₗ[R] (subcomplexOf R U).complex.H n
  /-- Factorization of `inducedMap R (incl U)` through `(subcomplexOf R U).inclusion`. -/
  subspace_factorization : (subcomplexOf R U).inclusion.comp (subspaceMap R U) =
    inducedMap R (incl U)
  /-- Support carrier union law for sets of singular simplices. -/
  carrier_union_law : ∀ n (S T : Set (SingularSimplex X n)),
    carrier R (S ∪ T) = carrier R S ⊔ carrier R T
  /-- Every singular chain has compact support set in `X`. -/
  compact_support : ∀ n (x : Chains R X n), IsCompact (supportSet x)
  /-- Identity law for induced relative chain maps on `(X, U)`. -/
  relative_id : Rel.inducedRelativeMap R U U (ContinuousMap.id X) (mapsTo_id U) =
    ChainMap.id (Rel.relativeComplex R U)
  /-- Inclusion compatibility between `inducedRelativeMap` and `Subcomplex.extend`. -/
  relative_inclusion : ∀ {V : Set X} (h : U ⊆ V),
    Rel.inducedRelativeMap R U V (ContinuousMap.id X) h = Subcomplex.extend (subcomplex_mono h)

namespace SingularChainFunctorSubcomplexPackage

variable (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X] (U : Set X)

/-- Canonical construction of `SingularChainFunctorSubcomplexPackage` for any ring `R` and pair
`(X, U)`. -/
def build : SingularChainFunctorSubcomplexPackage R X U where
  boundary_sq := (singularComplex R X).sq
  induced_id := inducedMap_id R X
  induced_comp f g := inducedMap_comp R f g
  pushforward_comm_boundary f := commutes_boundary R f
  pair_shortExact := (subcomplexOf R U).shortExact
  subspace_quasiIso := q_on R U
  subspaceEquiv n := (subspaceMap R U).homologyEquiv (q_on R U) n
  subspace_factorization := take_site R U
  carrier_union_law _ _ _ := carrier_union
  compact_support _ x := isCompact_supportSet x
  relative_id := Rel.inducedRelativeMap_id R U
  relative_inclusion h := Rel.inducedRelativeMap_inclusion R h

variable {R X U}

/-- Any continuous map of pairs `f : (X, U) → (Y, V)` yields a commuting quotient transition square
whose quotient map is a quasi-isomorphism whenever both `f` and its restriction are. -/
theorem quotient_transition {Y : Type*} [TopologicalSpace Y] {V : Set Y} (f : C(X, Y))
    (hf : MapsTo f U V) :
    (subcomplexOf R V).quotientMap.comp (inducedMap R f) =
      (Rel.inducedRelativeMap R U V f hf).comp (subcomplexOf R U).quotientMap ∧
      ((inducedMap R f).IsQuasiIso →
        (Subcomplex.mapSubcomplex (A := subcomplexOf R U) (F := subcomplexOf R V)
          (f := inducedMap R f) (pushforward_support R f hf)).IsQuasiIso →
        (Rel.inducedRelativeMap R U V f hf).IsQuasiIso) :=
  ⟨Subcomplex.quotient_commutes (pushforward_support R f hf),
    Subcomplex.quasi_tr (pushforward_support R f hf)⟩

/-- For any intermediate subspace `U ⊆ V ⊆ X`, the triple `(X, V, U)` yields a short exact
sequence of quotient complexes `0 → C_*(V)/C_*(U) → C_*(X, U) → C_*(X, V) → 0`. -/
theorem triple_shortExact {V : Set X} (h : U ⊆ V) :
    ShortExact (tripleInclusion (subcomplex_mono (R := R) h))
      (Subcomplex.extend (subcomplex_mono (R := R) h)) :=
  shortExact_triple (subcomplex_mono (R := R) h)

/-- Support intersection law for subcomplexes `U ∩ V`. -/
theorem inter_subcomplex (V : Set X) :
    subcomplexOf R (U ∩ V) = subcomplexOf R U ⊓ subcomplexOf R V :=
  subcomplex_inter

end SingularChainFunctorSubcomplexPackage

end FunctorAndSubcomplex

/-!
## Section 2: Homotopy Invariance, Contractibility & Low-Degree Homology
-/

section HomotopyAndContractibility

section AcyclicModelsAndCones

variable (R : Type*) [CommRing R]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Any two universal chains with equal degree-zero augmentation induce identical maps on homology
for every evaluation of a contractible `UniversalFaces` model. -/
theorem universal_homologous_of_augmentation_eq {A : UniversalFaces}
    (U : A.Evaluation X Y) (H : A.ContractionData) (p q : A.Chain R)
    (he : Chains.augmentation R (p.x 0) = Chains.augmentation R (q.x 0)) (n : ℕ) :
    (U.chainMap p).homologyMap n = (U.chainMap q).homologyMap n :=
  ChainMap.homologous _ _ (U.chainHomotopy p q H he) n

/-- The acyclic-model extension preserves the degree-zero universal chain identically. -/
theorem universal_extension_zero {A : UniversalFaces} (H : A.ContractionData)
    (x₀ : A.modelChains R 0 0) :
    (H.extension x₀).x 0 = x₀ :=
  rfl

/-- Explicit boundary evaluation formula for universal acyclic-model chains. -/
theorem universal_boundary_formula {A : UniversalFaces} (U : A.Evaluation X Y)
    {n m : ℕ} (t : SingularSimplex X (n + 1)) (c : A.modelChains R n m) :
    pushforward R (U.act t) m (A.alternatingPushforward R n m c) =
      U.evaluateChains c (boundary R n (generator t)) :=
  U.boundary_formula t c

/-- The point-projection chain map sending degree-0 chains to `augmentation(x) • [w]` and all
positive-degree chains to `0`. -/
def pointProjChainMap (w : X) : ChainMap (singularComplex R X) (singularComplex R X) where
  f
    | 0 => (LinearMap.toSpanSingleton R _ (Paths.pointChain R w)).comp (Chains.augmentation R)
    | _ + 1 => 0
  comm n x := by
    cases n with
    | zero =>
      change Chains R X 1 at x
      change Chains.augmentation R (boundary R 0 x) • Paths.pointChain R w = boundary R 0 0
      rw [Chains.augmentation_boundary, zero_smul, map_zero]
    | succ n =>
      change (0 : Chains R X (n + 1)) = boundary R (n + 1) 0
      rw [map_zero]

/-- A contracting homotopy `H : ContractionTo w` defines an explicit chain homotopy between the
identity chain map and `pointProjChainMap R w`. -/
def coneHomotopy {w : X} (H : ContractionTo w) :
    ChainMap.Homotopy (ChainMap.id (singularComplex R X)) (pointProjChainMap R w) where
  h n := cone R H n
  zero x := by
    change Chains R X 0 at x
    change x - Chains.augmentation R x • Paths.pointChain R w = boundary R 0 (cone R H 0 x)
    exact (boundary_cone_zero R H x).symm
  suc n x := by
    change Chains R X (n + 1) at x
    change x - 0 = boundary R (n + 1) (cone R H (n + 1) x) + cone R H n (boundary R n x)
    rw [boundary_cone_succ, sub_zero, sub_add_cancel]

/-- On homology, a contracting homotopy equates the identity map with `pointProjChainMap`. -/
theorem homologyMap_id_eq_pointProj {w : X} (H : ContractionTo w) (n : ℕ) :
    LinearMap.id = (pointProjChainMap R w).homologyMap n := by
  rw [← ChainMap.homologyMap_id (singularComplex R X) n]
  exact ChainMap.homologous _ _ (coneHomotopy R H) n

/-- Complete homology profile of a contractible space: `H_0(X; R) ≃ₗ[R] R` and `H_{n+1}(X; R)`
is trivial for every `n`. -/
theorem contractible_homology_profile [ContractibleSpace X] :
    Nonempty (Homology R X 0 ≃ₗ[R] R) ∧ ∀ n, Subsingleton (Homology R X (n + 1)) :=
  ⟨⟨Homology.degreeZeroEquiv R X⟩, fun n ↦ vanishes_of_contractible R n⟩

/-- Dimension axiom on `Unit`: `H_0(Unit; R) ≃ₗ[R] R` and `H_{n+1}(Unit; R) = 0`. -/
theorem dimension_axiom_unit :
    Nonempty (Homology R Unit 0 ≃ₗ[R] R) ∧ ∀ n, Subsingleton (Homology R Unit (n + 1)) :=
  contractible_homology_profile R

end AcyclicModelsAndCones

section PrismHomotopyInvariance

variable (R : Type*) [CommRing R]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Linear equivalence on singular homology induced by a homotopy equivalence `X ≃ₕ Y`. -/
def homotopyEquivLinearEquiv (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Homology R X n ≃ₗ[R] Homology R Y n :=
  (inducedMap R e.toFun).homologyEquiv (Homology.via_he R e) n

/-- The inverse of `homotopyEquivLinearEquiv R e n` is induced by `e.invFun`. -/
theorem homotopyEquivLinearEquiv_symm_eq (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    (homotopyEquivLinearEquiv R e n).symm.toLinearMap = Homology.inducedLinearMap R e.invFun n := by
  apply LinearMap.ext
  intro y
  apply (homotopyEquivLinearEquiv R e n).injective
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  change y = Homology.inducedLinearMap R e.toFun n (Homology.inducedLinearMap R e.invFun n y)
  rw [← LinearMap.comp_apply, ← Homology.m_comp, Homology.map_eq_of_homotopy R e.right_inv,
    Homology.m_id, LinearMap.id_apply]

/-- Relative homotopy equivalence criterion: if `f : (X, U) → (Y, V)` and `g : (Y, V) → (X, U)`
are mutually inverse up to homotopies of pairs, then `Rel.inducedRelativeMap R U V f hf` is a
quasi-isomorphism. -/
theorem relative_isQuasiIso_of_pairHomotopyEquiv {U : Set X} {V : Set Y}
    (f : C(X, Y)) (g : C(Y, X)) (hf : MapsTo f U V) (hg : MapsTo g V U)
    (HL : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X))
    (hLU : ∀ t : I, ∀ x ∈ U, HL (t, x) ∈ U)
    (HR : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Y))
    (hRV : ∀ t : I, ∀ y ∈ V, HR (t, y) ∈ V) :
    (Rel.inducedRelativeMap R U V f hf).IsQuasiIso := by
  intro n
  have hLcomp :
      ((Rel.inducedRelativeMap R V U g hg).homologyMap n).comp
        ((Rel.inducedRelativeMap R U V f hf).homologyMap n) = LinearMap.id := by
    rw [← ChainMap.homologyMap_comp, ← Rel.inducedRelativeMap_comp R U V f U g hf hg,
      Prism.relativeHomologyMap_eq R HL hLU (hg.comp hf) (mapsTo_id U) n,
      Rel.inducedRelativeMap_id R U, ChainMap.homologyMap_id]
  have hRcomp :
      ((Rel.inducedRelativeMap R U V f hf).homologyMap n).comp
        ((Rel.inducedRelativeMap R V U g hg).homologyMap n) = LinearMap.id := by
    rw [← ChainMap.homologyMap_comp, ← Rel.inducedRelativeMap_comp R V U g V f hg hf,
      Prism.relativeHomologyMap_eq R HR hRV (hf.comp hg) (mapsTo_id V) n,
      Rel.inducedRelativeMap_id R V, ChainMap.homologyMap_id]
  exact ⟨LeftInverse.injective
      (g := (Rel.inducedRelativeMap R V U g hg).homologyMap n)
      (fun x ↦ DFunLike.congr_fun hLcomp x),
    RightInverse.surjective
      (g := (Rel.inducedRelativeMap R V U g hg).homologyMap n)
      (fun x ↦ DFunLike.congr_fun hRcomp x)⟩

/-- Relative homology equivalence induced by a pair homotopy equivalence. -/
def relativeEquivOfPairHomotopyEquiv {U : Set X} {V : Set Y}
    (f : C(X, Y)) (g : C(Y, X)) (hf : MapsTo f U V) (hg : MapsTo g V U)
    (HL : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X))
    (hLU : ∀ t : I, ∀ x ∈ U, HL (t, x) ∈ U)
    (HR : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Y))
    (hRV : ∀ t : I, ∀ y ∈ V, HR (t, y) ∈ V) (n : ℕ) :
    Rel.relativeHomology R U n ≃ₗ[R] Rel.relativeHomology R V n :=
  (Rel.inducedRelativeMap R U V f hf).homologyEquiv
    (relative_isQuasiIso_of_pairHomotopyEquiv R f g hf hg HL hLU HR hRV) n

end PrismHomotopyInvariance

section LowDegreeAndHurewicz

variable (R : Type*) [CommRing R]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every loop `p : Path x x` gives a singular 1-cycle `Paths.pathChain R p`. -/
theorem loopChain_mem_cycles {x : X} (p : Path x x) :
    Paths.pathChain R p ∈ (singularComplex R X).Z 1 :=
  ((singularComplex R X).cycle_succ_iff 0 (Paths.pathChain R p)).mpr (by
    change boundary R 0 (Paths.pathChain R p) = 0
    rw [Paths.boundary_pathChain, sub_self])

/-- The degree-one singular homology class represented by a loop `p : Path x x`. -/
def loopClass {x : X} (p : Path x x) : Homology R X 1 :=
  (singularComplex R X).cl (Paths.pathChain R p) (loopChain_mem_cycles R p)

/-- Homotopic loops represent the same class in `H_1(X; R)`. -/
theorem loopClass_eq_of_homotopic {x : X} {p q : Path x x} (h : p.Homotopic q) :
    loopClass R p = loopClass R q :=
  ((singularComplex R X).class_eq_iff _ _).mpr (Paths.boundary_path_difference R h.some)

/-- Concatenation of loops maps to addition in `H_1(X; R)`. -/
theorem loopClass_trans {x : X} (p q : Path x x) :
    loopClass R (p.trans q) = loopClass R p + loopClass R q := by
  rw [loopClass, loopClass, loopClass]
  refine Eq.trans ?_ ((singularComplex R X).add_cl (loopChain_mem_cycles R p)
    (loopChain_mem_cycles R q))
  refine ((singularComplex R X).class_eq_iff _ _).mpr ?_
  have h := Paths.boundary_of_concatenation R p q
  have heq : Paths.pathChain R (p.trans q) - (Paths.pathChain R p + Paths.pathChain R q) =
      Paths.pathChain R (p.trans q) - Paths.pathChain R p - Paths.pathChain R q := by abel
  change Paths.pathChain R (p.trans q) - (Paths.pathChain R p + Paths.pathChain R q) ∈
    LinearMap.range (boundary R 1)
  rw [heq]
  exact h

/-- The constant loop represents zero in `H_1(X; R)`. -/
theorem loopClass_refl (x : X) : loopClass R (Path.refl x) = 0 :=
  ((singularComplex R X).class_eq_zero_iff (loopChain_mem_cycles R (Path.refl x))).mpr
    (Paths.boundary_of_supported_point R x (of_generator (fun _ ↦ rfl)))

/-- Reversing a loop negates its class in `H_1(X; R)`. -/
theorem loopClass_symm {x : X} (p : Path x x) :
    loopClass R p.symm = -loopClass R p := by
  have hsum : loopClass R p + loopClass R p.symm = 0 := by
    rw [← loopClass_trans, loopClass_eq_of_homotopic R (Path.Homotopic.trans_symm p),
      loopClass_refl]
  exact eq_neg_of_add_eq_zero_right hsum

/-- Naturality of the loop homology class under continuous maps. -/
theorem loopClass_natural (f : C(X, Y)) {x : X} (p : Path x x) :
    Homology.inducedLinearMap R f 1 (loopClass R p) = loopClass R (p.map f.continuous) := by
  refine ((singularComplex R Y).class_eq_iff _ _).mpr ?_
  have hpush : pushforward R f 1 (Paths.pathChain R p) =
      Paths.pathChain R (p.map f.continuous) := by
    unfold Paths.pathChain
    rw [pushforward_generator]
    rfl
  change pushforward R f 1 (Paths.pathChain R p) - Paths.pathChain R (p.map f.continuous) ∈
    LinearMap.range (boundary R 1)
  rw [hpush, sub_self]
  exact Submodule.zero_mem _

/-- Well-defined Hurewicz map from homotopy classes of loops `π₁(X, x)` to `H_1(X; R)`. -/
def hurewiczQuotient (x : X) : Path.Homotopic.Quotient x x → Homology R X 1 :=
  Quotient.lift (loopClass R) (fun _ _ h ↦ loopClass_eq_of_homotopic R h)

/-- Naturality of `degreeZeroEquiv` for maps between path-connected spaces. -/
theorem degreeZeroEquiv_natural [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) (x : Homology R X 0) :
    Homology.degreeZeroEquiv R Y (Homology.inducedLinearMap R f 0 x) =
      Homology.degreeZeroEquiv R X x :=
  Homology.augmentation_natural R f x

/-- Simply connected spaces have `H_0(X; R) ≃ₗ[R] R` and `H_1(X; R) = 0`. -/
theorem simplyConnected_lowDegrees [SimplyConnectedSpace X] :
    Nonempty (Homology R X 0 ≃ₗ[R] R) ∧ Subsingleton (Homology R X 1) :=
  ⟨⟨Homology.degreeZeroEquiv R X⟩, Paths.vanishes_first R⟩

end LowDegreeAndHurewicz

/-- **Package 2 (`Cone`, `Prism`, `LowDegrees`, `UniversalChains`)**:
Unified acyclic-model chain homotopy, cone contraction, prism homotopy invariance, and
low-degree path/loop homology package for a space `X` over a commutative ring `R`. -/
structure HomotopyInvarianceContractibilityPackage.{u, v} (R : Type u) [CommRing R] (X : Type v)
    [TopologicalSpace X] where
  /-- Universal acyclic-model boundary evaluation formula on `Prism.prism`. -/
  universal_boundary : ∀ {Y : Type v} [TopologicalSpace Y] (U : Prism.prism.Evaluation X Y)
    {n m : ℕ} (t : SingularSimplex X (n + 1)) (c : Prism.prism.modelChains R n m),
    pushforward R (U.act t) m (Prism.prism.alternatingPushforward R n m c) =
      U.evaluateChains c (boundary R n (generator t))
  /-- Explicit cone chain homotopy from the identity to point projection. -/
  coneHomotopyMap : ∀ {w : X} (_ : ContractionTo w),
    ChainMap.Homotopy (ChainMap.id (singularComplex R X)) (pointProjChainMap R w)
  /-- Cone contraction boundary identity in degree `0`. -/
  cone_boundary_zero : ∀ {w : X} (H : ContractionTo w) (x : Chains R X 0),
    boundary R 0 (cone R H 0 x) =
      x - Chains.augmentation R x • generator (ContinuousMap.const (DomainSimplex 0) w)
  /-- Cone contraction boundary identity in positive degrees. -/
  cone_boundary_succ : ∀ {w : X} (H : ContractionTo w) {n : ℕ} (x : Chains R X (n + 1)),
    boundary R (n + 1) (cone R H (n + 1) x) = x - cone R H n (boundary R n x)
  /-- Contractible spaces have vanishing positive-degree singular homology. -/
  contractible_vanishes : ContractibleSpace X → ∀ n, Subsingleton (Homology R X (n + 1))
  /-- Homotopic maps induce identical linear maps on singular homology. -/
  homotopy_invariant : ∀ {Y : Type v} [TopologicalSpace Y] {f g : C(X, Y)},
    ContinuousMap.Homotopic f g → ∀ n,
      Homology.inducedLinearMap R f n = Homology.inducedLinearMap R g n
  /-- Homotopy equivalences induce quasi-isomorphisms on singular chain complexes. -/
  homotopyEquiv_quasiIso : ∀ {Y : Type v} [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y), (inducedMap R e.toFun).IsQuasiIso
  /-- Path concatenation equals the sum of path chains modulo 1-boundaries. -/
  path_concatenation_boundary : ∀ {x y z : X} (p : Path x y) (q : Path y z),
    Paths.pathChain R (p.trans q) - Paths.pathChain R p - Paths.pathChain R q ∈
      LinearMap.range (boundary R 1)
  /-- Degree-zero homology of a path-connected space is canonically `R`. -/
  degreeZero_of_pathConnected : PathConnectedSpace X → Nonempty (Homology R X 0 ≃ₗ[R] R)
  /-- Simply connected spaces have vanishing first singular homology. -/
  simplyConnected_vanishes_first : SimplyConnectedSpace X → Subsingleton (Homology R X 1)

namespace HomotopyInvarianceContractibilityPackage

variable (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X]

/-- Canonical construction of `HomotopyInvarianceContractibilityPackage` for any ring `R` and
space `X`. -/
def build : HomotopyInvarianceContractibilityPackage R X where
  universal_boundary := by intro _ _ U _ _ t c; exact U.boundary_formula t c
  coneHomotopyMap := fun H ↦ coneHomotopy R H
  cone_boundary_zero := fun H x ↦ boundary_cone_zero R H x
  cone_boundary_succ := by intro _ H _ x; exact boundary_cone_succ R H x
  contractible_vanishes h n := @vanishes_of_contractible R _ X _ h n
  homotopy_invariant := fun h n ↦ Homology.map_eq_of_homotopy R h n
  homotopyEquiv_quasiIso := fun e ↦ Homology.via_he R e
  path_concatenation_boundary := fun p q ↦ Paths.boundary_of_concatenation R p q
  degreeZero_of_pathConnected h := ⟨@Homology.degreeZeroEquiv R _ X _ h⟩
  simplyConnected_vanishes_first h := @Paths.vanishes_first R _ X _ h

variable {R X}

/-- Homology equivalence induced by any homotopy equivalence `X ≃ₕ Y`. -/
def equivOfHomotopyEquiv.{u, v} {R : Type u} [CommRing R] {X Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (P : HomotopyInvarianceContractibilityPackage R X)
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Homology R X n ≃ₗ[R] Homology R Y n :=
  (inducedMap R e.toFun).homologyEquiv (P.homotopyEquiv_quasiIso e) n

/-- Homology equivalence induced by any homeomorphism `X ≃ₜ Y`. -/
def equivOfHomeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    Homology R X n ≃ₗ[R] Homology R Y n :=
  Homology.homeomorphEquiv R e n

/-- If `X` is homotopy equivalent to a contractible space `Y`, then all positive-degree singular
homology groups of `X` vanish. -/
theorem vanishes_of_homotopyEquiv_contractible.{u, v} {R : Type u} [CommRing R] {X Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [ContractibleSpace Y]
    (P : HomotopyInvarianceContractibilityPackage R X)
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Subsingleton (Homology R X (n + 1)) := by
  have : Subsingleton (Homology R Y (n + 1)) := vanishes_of_contractible R n
  exact (P.equivOfHomotopyEquiv e (n + 1)).injective.subsingleton

/-- If `X` is homotopy equivalent to a simply connected space `Y`, then `H_1(X; R) = 0`. -/
theorem vanishes_first_of_homotopyEquiv_simplyConnected.{u, v} {R : Type u} [CommRing R]
    {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (P : HomotopyInvarianceContractibilityPackage R X)
    (e : ContinuousMap.HomotopyEquiv X Y) :
    Subsingleton (Homology R X 1) := by
  have : Subsingleton (Homology R Y 1) := Paths.vanishes_first R
  exact (P.equivOfHomotopyEquiv e 1).injective.subsingleton

/-- Loop Hurewicz homomorphism laws bundled from `LowDegrees`. -/
theorem loop_homomorphism_laws {x : X} (p q : Path x x) :
    loopClass R (p.trans q) = loopClass R p + loopClass R q ∧
      loopClass R (Path.refl x) = 0 ∧
      loopClass R p.symm = -loopClass R p :=
  ⟨loopClass_trans R p q, loopClass_refl R x, loopClass_symm R p⟩

end HomotopyInvarianceContractibilityPackage

end HomotopyAndContractibility

/-!
## Section 3: Barycentric Subdivision & Exponential Mesh Decay
-/

section BarycentricSubdivision

section MeshGeometry

/-- `meshRatio 0 = 0`. -/
theorem meshRatio_zero : Diameter.meshRatio 0 = 0 := by
  simp [Diameter.meshRatio]

/-- `meshRatio n` is strictly positive for positive `n`. -/
theorem meshRatio_pos {n : ℕ} (hn : 0 < n) : 0 < Diameter.meshRatio n := by
  unfold Diameter.meshRatio
  positivity

/-- Exponential decay: `(n / (n + 1)) ^ k → 0` as `k → ∞`. -/
theorem meshRatio_pow_tendsto_zero (n : ℕ) :
    Tendsto (fun k : ℕ ↦ Diameter.meshRatio n ^ k) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (Diameter.meshRatio_bounds n).1
    (Diameter.meshRatio_bounds n).2

/-- For every `ε > 0` and dimension `n`, there exists `k` such that `meshRatio n ^ k < ε`. -/
theorem exists_meshRatio_pow_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, Diameter.meshRatio n ^ k < ε :=
  ((meshRatio_pow_tendsto_zero n).eventually (gt_mem_nhds hε)).exists

/-- Monotonicity of `Diameter.DiameterLE` in the upper bound `a`. -/
theorem diameterLE_mono {m n : ℕ} {f : SingularSimplex (DomainSimplex m) n} {a b : ℝ}
    (hf : Diameter.DiameterLE f a) (hab : a ≤ b) : Diameter.DiameterLE f b :=
  fun x y ↦ (hf x y).trans hab

/-- Monotonicity of `Subdivision.smallAffineChains` in the diameter bound `a`. -/
theorem smallAffineChains_mono (R : Type*) [CommRing R] {n m : ℕ} {a b : ℝ} (hab : a ≤ b) :
    Subdivision.smallAffineChains R n m a ≤ Subdivision.smallAffineChains R n m b := by
  apply carrier_le
  rintro f ⟨haff, hdiam⟩
  exact of_generator ⟨haff, diameterLE_mono hdiam hab⟩

end MeshGeometry

section IteratedSubdivisionHomotopy

variable (R : Type*) [CommRing R]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Iterated barycentric subdivision as a chain endomorphism of `singularComplex R X`. -/
def iterateChainMap (k : ℕ) : ChainMap (singularComplex R X) (singularComplex R X) where
  f n := Subdivision.iterate R k n
  comm n x := by
    change Chains R X (n + 1) at x
    change Subdivision.iterate R k n (boundary R n x) =
      boundary R n (Subdivision.iterate R k (n + 1) x)
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Subdivision.iterate_succ, Subdivision.iterate_succ, ih]
      exact (Subdivision.subdivision R).comm n (Subdivision.iterate R k (n + 1) x)

/-- Zero-fold iterated subdivision is the identity chain map. -/
theorem iterateChainMap_zero :
    iterateChainMap (X := X) R 0 = ChainMap.id (singularComplex R X) :=
  ChainMap.ext rfl

/-- Step law for iterated subdivision chain maps. -/
theorem iterateChainMap_succ (k : ℕ) :
    iterateChainMap (X := X) R (k + 1) =
      (Subdivision.subdivision R).comp (iterateChainMap R k) := by
  apply ChainMap.ext
  funext n
  apply LinearMap.ext
  intro x
  exact Subdivision.iterate_succ R k x

/-- Semigroup law for iterated subdivision chain maps. -/
theorem iterateChainMap_add (k l : ℕ) :
    iterateChainMap (X := X) R (k + l) =
      (iterateChainMap R k).comp (iterateChainMap R l) := by
  induction k with
  | zero =>
    rw [zero_add, iterateChainMap_zero, chainMap_id_comp]
  | succ k ih =>
    rw [Nat.succ_add, iterateChainMap_succ, iterateChainMap_succ, ih, chainMap_comp_assoc]

/-- Naturality of iterated barycentric subdivision with respect to continuous maps. -/
theorem iterateChainMap_natural (k : ℕ) (f : C(X, Y)) :
    (iterateChainMap R k).comp (inducedMap R f) =
      (inducedMap R f).comp (iterateChainMap R k) := by
  apply ChainMap.ext
  funext n
  apply LinearMap.ext
  intro x
  exact Subdivision.iterate_pushforward R k f x

/-- Iterated subdivision preserves every subspace subcomplex `supportedIn R U n`. -/
theorem iterate_support (U : Set X) (k n : ℕ) :
    supportedIn R U n ≤ (supportedIn R U n).comap (Subdivision.iterate R k n) := by
  induction k with
  | zero => intro x hx; exact hx
  | succ k ih =>
    intro x hx
    change Subdivision.iterate R (k + 1) n x ∈ supportedIn R U n
    rw [Subdivision.iterate_succ]
    exact Subdivision.subdivide_support R U n (ih hx)

/-- Iterated subdivision does not enlarge the support set of a singular chain. -/
theorem supportSet_iterate_subset (k : ℕ) {n : ℕ} (x : Chains R X n) :
    supportSet (Subdivision.iterate R k n x) ⊆ supportSet x :=
  (mem_supportedIn_iff (Subdivision.iterate R k n x)).mp
    (iterate_support R (supportSet x) k n (mem_supportedIn_support x))

/-- Explicit chain homotopy between the identity and single-step barycentric subdivision. -/
def idHomotopySubdivision :
    ChainMap.Homotopy (ChainMap.id (singularComplex R X)) (Subdivision.subdivision R) where
  h n := Subdivision.homotopyMap R n
  zero x := Subdivision.homotopy_zero R x
  suc _ x := Subdivision.homotopy_succ R x

/-- Telescoping homotopy operator `T_k = ∑_{i < k} H ∘ S^i` witnessing `id ~ S^k`. -/
def iterateHomotopyOp : ℕ → ∀ n, Chains R X n →ₗ[R] Chains R X (n + 1)
  | 0, _ => 0
  | k + 1, n =>
    iterateHomotopyOp k n + (Subdivision.homotopyMap R n).comp (Subdivision.iterate R k n)

/-- The telescoping homotopy operator preserves every subspace support `supportedIn R U`. -/
theorem iterateHomotopyOp_support (U : Set X) (k n : ℕ) :
    supportedIn R U n ≤ (supportedIn R U (n + 1)).comap (iterateHomotopyOp R k n) := by
  induction k with
  | zero =>
    intro _ _
    exact Submodule.zero_mem (supportedIn R U (n + 1))
  | succ k ih =>
    intro x hx
    change iterateHomotopyOp R k n x +
      Subdivision.homotopyMap R n (Subdivision.iterate R k n x) ∈ supportedIn R U (n + 1)
    exact Submodule.add_mem _ (ih hx)
      (Subdivision.homotopy_support R U n (iterate_support R U k n hx))

/-- The telescoping homotopy operator does not enlarge chain support sets. -/
theorem supportSet_iterateHomotopyOp_subset (k : ℕ) {n : ℕ} (x : Chains R X n) :
    supportSet (iterateHomotopyOp R k n x) ⊆ supportSet x :=
  (mem_supportedIn_iff (iterateHomotopyOp R k n x)).mp
    (iterateHomotopyOp_support R (supportSet x) k n (mem_supportedIn_support x))

/-- Explicit chain homotopy between `ChainMap.id` and `iterateChainMap R k`. -/
def idHomotopyIterate (k : ℕ) :
    ChainMap.Homotopy (ChainMap.id (singularComplex R X)) (iterateChainMap R k) where
  h n := iterateHomotopyOp R k n
  zero x := by
    change Chains R X 0 at x
    change x - Subdivision.iterate R k 0 x = boundary R 0 (iterateHomotopyOp R k 0 x)
    induction k with
    | zero => simp [Subdivision.iterate_zero, iterateHomotopyOp]
    | succ k ih =>
      change x - Subdivision.iterate R (k + 1) 0 x =
        boundary R 0 (iterateHomotopyOp R k 0 x +
          Subdivision.homotopyMap R 0 (Subdivision.iterate R k 0 x))
      rw [Subdivision.iterate_succ, map_add, ← ih, ← Subdivision.homotopy_zero R]
      abel
  suc n x := by
    change Chains R X (n + 1) at x
    change x - Subdivision.iterate R k (n + 1) x =
      boundary R (n + 1) (iterateHomotopyOp R k (n + 1) x) +
        iterateHomotopyOp R k n (boundary R n x)
    induction k with
    | zero => simp [Subdivision.iterate_zero, iterateHomotopyOp]
    | succ k ih =>
      change x - Subdivision.iterate R (k + 1) (n + 1) x =
        boundary R (n + 1) (iterateHomotopyOp R k (n + 1) x +
          Subdivision.homotopyMap R (n + 1) (Subdivision.iterate R k (n + 1) x)) +
        (iterateHomotopyOp R k n (boundary R n x) +
          Subdivision.homotopyMap R n (Subdivision.iterate R k n (boundary R n x)))
      have hcomm : Subdivision.iterate R k n (boundary R n x) =
          boundary R n (Subdivision.iterate R k (n + 1) x) :=
        (iterateChainMap R k).comm n x
      have hstep := Subdivision.homotopy_succ R (Subdivision.iterate R k (n + 1) x)
      rw [Subdivision.iterate_succ, map_add, hcomm]
      calc
        x - Subdivision.subdivide R (n + 1) (Subdivision.iterate R k (n + 1) x) =
            (x - Subdivision.iterate R k (n + 1) x) +
              (Subdivision.iterate R k (n + 1) x -
                Subdivision.subdivide R (n + 1) (Subdivision.iterate R k (n + 1) x)) := by abel
        _ = (boundary R (n + 1) (iterateHomotopyOp R k (n + 1) x) +
              iterateHomotopyOp R k n (boundary R n x)) +
            (boundary R (n + 1) (Subdivision.homotopyMap R (n + 1)
              (Subdivision.iterate R k (n + 1) x)) +
              Subdivision.homotopyMap R n
                (boundary R n (Subdivision.iterate R k (n + 1) x))) := by rw [ih, hstep]
        _ = boundary R (n + 1) (iterateHomotopyOp R k (n + 1) x) +
              boundary R (n + 1) (Subdivision.homotopyMap R (n + 1)
                (Subdivision.iterate R k (n + 1) x)) +
            (iterateHomotopyOp R k n (boundary R n x) +
              Subdivision.homotopyMap R n
                (boundary R n (Subdivision.iterate R k (n + 1) x))) := by abel

/-- Iterated barycentric subdivision induces the identity on singular homology in every degree. -/
theorem iterateChainMap_homologyMap_eq_id (k n : ℕ) :
    (iterateChainMap (X := X) R k).homologyMap n = LinearMap.id := by
  rw [← ChainMap.homologous _ _ (idHomotopyIterate R k) n, ChainMap.homologyMap_id]

/-- Iterated barycentric subdivision is a quasi-isomorphism for every `k`. -/
theorem iterateChainMap_isQuasiIso (k : ℕ) :
    (iterateChainMap (X := X) R k).IsQuasiIso := by
  intro n
  rw [iterateChainMap_homologyMap_eq_id]
  exact bijective_id

/-- Relative iterated barycentric subdivision on `C_*(X, U)`. -/
def relativeIterateChainMap (U : Set X) (k : ℕ) :
    ChainMap (Rel.relativeComplex R U) (Rel.relativeComplex R U) :=
  Subcomplex.quotientChainMap (A := subcomplexOf R U) (F := subcomplexOf R U)
    (f := iterateChainMap R k) (iterate_support R U k)

/-- Explicit relative chain homotopy between `id` and `relativeIterateChainMap R U k`. -/
def relativeIdHomotopyIterate (U : Set X) (k : ℕ) :
    ChainMap.Homotopy (ChainMap.id (Rel.relativeComplex R U)) (relativeIterateChainMap R U k) where
  h n := (supportedIn R U n).mapQ (supportedIn R U (n + 1)) (iterateHomotopyOp R k n)
    (iterateHomotopyOp_support R U k n)
  zero x := by
    obtain ⟨u, rfl⟩ := (subcomplexOf R U).shortExact.sur 0 x
    change Chains R X 0 at u
    change (supportedIn R U 0).mkQ u -
        (supportedIn R U 0).mkQ (Subdivision.iterate R k 0 u) =
      (supportedIn R U 0).mkQ (boundary R 0 (iterateHomotopyOp R k 0 u))
    rw [← map_sub]
    exact congrArg (supportedIn R U 0).mkQ ((idHomotopyIterate R k).zero u)
  suc n x := by
    obtain ⟨u, rfl⟩ := (subcomplexOf R U).shortExact.sur (n + 1) x
    change Chains R X (n + 1) at u
    change (supportedIn R U (n + 1)).mkQ u -
        (supportedIn R U (n + 1)).mkQ (Subdivision.iterate R k (n + 1) u) =
      (supportedIn R U (n + 1)).mkQ (boundary R (n + 1) (iterateHomotopyOp R k (n + 1) u)) +
      (supportedIn R U (n + 1)).mkQ (iterateHomotopyOp R k n (boundary R n u))
    rw [← map_sub, ← map_add]
    exact congrArg (supportedIn R U (n + 1)).mkQ ((idHomotopyIterate R k).suc n u)

/-- Relative iterated barycentric subdivision induces the identity on `H_n(X, U; R)`. -/
theorem relativeIterateChainMap_homologyMap_eq_id (U : Set X) (k n : ℕ) :
    (relativeIterateChainMap R U k).homologyMap n = LinearMap.id := by
  rw [← ChainMap.homologous _ _ (relativeIdHomotopyIterate R U k) n, ChainMap.homologyMap_id]

/-- Relative iterated barycentric subdivision is a quasi-isomorphism on `C_*(X, U)`. -/
theorem relativeIterateChainMap_isQuasiIso (U : Set X) (k : ℕ) :
    (relativeIterateChainMap R U k).IsQuasiIso := by
  intro n
  rw [relativeIterateChainMap_homologyMap_eq_id]
  exact bijective_id

/-- For any positive tolerance `ε > 0` and dimension `n`, sufficiently many barycentric subdivisions
make the universal identity `n`-simplex have mesh at most `ε`. -/
theorem exists_iterate_smallAffineChains (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, Subdivision.iterate R k n
      (generator (ContinuousMap.id (DomainSimplex n))) ∈
        Subdivision.smallAffineChains R n n ε := by
  obtain ⟨k, hk⟩ := exists_meshRatio_pow_lt n hε
  exact ⟨k, smallAffineChains_mono R hk.le (Subdivision.iterate_diameter_bound R k)⟩

end IteratedSubdivisionHomotopy

/-- **Package 3 (`Diameter`, `Subdivision`, `UniversalChains`)**:
Unified barycentric cone contraction, iterated subdivision naturality, exponential mesh decay,
and absolute/relative chain-homotopy equivalence package. -/
structure BarycentricSubdivisionMeshPackage.{u, v} (R : Type u) [CommRing R] (X : Type v)
    [TopologicalSpace X] where
  /-- Barycenter distance contraction on affine simplices. -/
  dist_to_barycenter : ∀ {m n : ℕ} (f : SingularSimplex (DomainSimplex m) n) (a : ℝ),
    Diameter.IsAffine f → Diameter.DiameterLE f a → ∀ x,
      dist (f x) (f (Diameter.barycenter n)) ≤ Diameter.meshRatio n * a
  /-- Barycentric cone diameter contraction bound. -/
  cone_diameter_le : ∀ {m n : ℕ} (a : ℝ)
    (t : SingularSimplex (DomainSimplex (n + 1)) n)
    (f : SingularSimplex (DomainSimplex m) (n + 1)),
    Diameter.IsAffine f → Diameter.DiameterLE f a → Diameter.IsAffine t →
    Diameter.DiameterLE (f.comp t) (Diameter.meshRatio n * a) →
    Diameter.DiameterLE (f.comp (Diameter.barycentricCone t)) (Diameter.meshRatio (n + 1) * a)
  /-- Mesh ratio bounds `0 ≤ n/(n+1) < 1`. -/
  mesh_bounds : ∀ n, 0 ≤ Diameter.meshRatio n ∧ Diameter.meshRatio n < 1
  /-- Exponential mesh decay `(n/(n+1))^k → 0`. -/
  mesh_decay : ∀ n, Tendsto (fun k : ℕ ↦ Diameter.meshRatio n ^ k) atTop (nhds 0)
  /-- Iterated barycentric subdivision diameter bound on the universal simplex. -/
  iterate_mesh_bound : ∀ (k n : ℕ),
    Subdivision.iterate R k n (generator (ContinuousMap.id (DomainSimplex n))) ∈
      Subdivision.smallAffineChains R n n (Diameter.meshRatio n ^ k)
  /-- Naturality of iterated barycentric subdivision under continuous maps. -/
  iterate_natural : ∀ {Y : Type v} [TopologicalSpace Y] (k n : ℕ) (f : C(X, Y))
    (x : Chains R X n),
    Subdivision.iterate R k n (pushforward R f n x) =
      pushforward R f n (Subdivision.iterate R k n x)
  /-- Support preservation for iterated subdivision. -/
  iterate_preserves_support : ∀ (U : Set X) (k n : ℕ),
    supportedIn R U n ≤ (supportedIn R U n).comap (Subdivision.iterate R k n)
  /-- Explicit chain homotopy from `id` to `iterateChainMap R k`. -/
  homotopyToId : ∀ k,
    ChainMap.Homotopy (ChainMap.id (singularComplex R X)) (iterateChainMap R k)
  /-- Iterated subdivision induces the identity on singular homology. -/
  homology_eq_id : ∀ k n, (iterateChainMap (X := X) R k).homologyMap n = LinearMap.id
  /-- Relative iterated subdivision is chain-homotopic to the identity on every pair `(X, U)`. -/
  relativeHomotopyToId : ∀ (U : Set X) (k : ℕ),
    ChainMap.Homotopy (ChainMap.id (Rel.relativeComplex R U)) (relativeIterateChainMap R U k)

namespace BarycentricSubdivisionMeshPackage

variable (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X]

/-- Canonical construction of `BarycentricSubdivisionMeshPackage` for any ring `R` and space `X`. -/
def build : BarycentricSubdivisionMeshPackage R X where
  dist_to_barycenter := fun f a hf hd x ↦ Diameter.dist_to_barycenter_le f a hf hd x
  cone_diameter_le := fun a t f hf hd ht he ↦ Diameter.diameterLE_cone a t f hf hd ht he
  mesh_bounds := Diameter.meshRatio_bounds
  mesh_decay := meshRatio_pow_tendsto_zero
  iterate_mesh_bound k _ := Subdivision.iterate_diameter_bound R k
  iterate_natural := fun k _ f x ↦ Subdivision.iterate_pushforward R k f x
  iterate_preserves_support U k n := iterate_support R U k n
  homotopyToId k := idHomotopyIterate R k
  homology_eq_id k n := iterateChainMap_homologyMap_eq_id R k n
  relativeHomotopyToId U k := relativeIdHomotopyIterate R U k

variable {R X}

/-- Every iterated subdivision chain map is a quasi-isomorphism on `singularComplex R X`. -/
theorem iterate_isQuasiIso (P : BarycentricSubdivisionMeshPackage R X) (k : ℕ) :
    (iterateChainMap (X := X) R k).IsQuasiIso := by
  intro n
  rw [P.homology_eq_id k n]
  exact bijective_id

/-- Every relative iterated subdivision chain map is a quasi-isomorphism on `C_*(X, U)`. -/
theorem relative_iterate_isQuasiIso (P : BarycentricSubdivisionMeshPackage R X) (U : Set X)
    (k : ℕ) :
    (relativeIterateChainMap R U k).IsQuasiIso := by
  intro n
  rw [← ChainMap.homologous _ _ (P.relativeHomotopyToId U k) n, ChainMap.homologyMap_id]
  exact bijective_id

/-- Any two iterations `S^k` and `S^l` of barycentric subdivision are chain-homotopic. -/
def iterateHomotopyIterate (P : BarycentricSubdivisionMeshPackage R X) (k l : ℕ) :
    (iterateChainMap (X := X) R k).Homotopy (iterateChainMap R l) :=
  homotopyTrans (homotopySymm (P.homotopyToId k)) (P.homotopyToId l)

/-- Any open cover `U, V` absorbs every chain in `U ∪ V` after finitely many subdivisions. -/
theorem eventually_small_of_open_cover {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {n : ℕ} (x : Chains R X n) (hx : x ∈ Excision.chainsInUnion R U V n) :
    ∀ᶠ k in atTop, Subdivision.iterate R k n x ∈ Excision.smallChains R U V n :=
  Excision.eventually_small R hU hV x hx

end BarycentricSubdivisionMeshPackage

end BarycentricSubdivision

/-!
## Section 4: Long Exact Sequences, Excision & Mayer–Vietoris
-/

section ExactSequenceExcisionAndMayerVietoris

section ExactTransferHelpers

variable {R : Type*} [CommRing R]
variable {M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
variable [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
variable [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
variable [Module R M₁] [Module R M₂] [Module R M₃]
variable [Module R N₁] [Module R N₂] [Module R N₃]

/-- Exactness is preserved under isomorphism of three-term sequences. -/
theorem exact_of_linearEquiv {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    {f' : N₁ →ₗ[R] N₂} {g' : N₂ →ₗ[R] N₃}
    (e₁ : M₁ ≃ₗ[R] N₁) (e₂ : M₂ ≃ₗ[R] N₂) (e₃ : M₃ ≃ₗ[R] N₃)
    (hf : ∀ x, e₂ (f x) = f' (e₁ x)) (hg : ∀ y, e₃ (g y) = g' (e₂ y))
    (hex : Exact f g) : Exact f' g' := by
  intro y
  obtain ⟨u, rfl⟩ := e₂.surjective y
  constructor
  · intro hy
    have hgu : g u = 0 := e₃.injective (by rw [hg u, hy, map_zero])
    obtain ⟨x, hx⟩ := (hex u).mp hgu
    exact ⟨e₁ x, by rw [← hf x, hx]⟩
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := e₁.surjective z
    have hfx : f x = u := e₂.injective (by rw [hf x, hz])
    rw [← hg u, (hex u).mpr ⟨x, hfx⟩, map_zero]

/-- Surjectivity is preserved under isomorphism of morphisms. -/
theorem surjective_of_linearEquiv {f : M₁ →ₗ[R] M₂} {f' : N₁ →ₗ[R] N₂}
    (e₁ : M₁ ≃ₗ[R] N₁) (e₂ : M₂ ≃ₗ[R] N₂)
    (hf : ∀ x, e₂ (f x) = f' (e₁ x)) (hsur : Surjective f) : Surjective f' := by
  intro y
  obtain ⟨u, rfl⟩ := e₂.surjective y
  obtain ⟨x, rfl⟩ := hsur u
  exact ⟨e₁ x, (hf x).symm⟩

end ExactTransferHelpers

section TopologicalPairLES

variable (R : Type*) [CommRing R]
variable {X : Type*} [TopologicalSpace X]

/-- The topological connecting homomorphism `∂ : H_{n+1}(X, U; R) →ₗ[R] H_n(↥U; R)` of a pair
`(X, U)`. -/
def pairConnectingMap (U : Set X) (n : ℕ) :
    Rel.relativeHomology R U (n + 1) →ₗ[R] Homology R ↥U n :=
  (Rel.subspaceHomologyEquiv R U n).symm.toLinearMap.comp
    ((subcomplexOf R U).shortExact.connectingMap n)

/-- Exactness at `H_n(X; R)` in the long exact sequence of the pair `(X, U)`. -/
theorem pair_exact_middle (U : Set X) (n : ℕ) :
    Exact (Homology.inducedLinearMap R (incl U) n)
      ((subcomplexOf R U).quotientMap.homologyMap n) := by
  refine exact_of_linearEquiv (Rel.subspaceHomologyEquiv R U n).symm (LinearEquiv.refl R _)
    (LinearEquiv.refl R _) ?_ (fun _ ↦ rfl) ((subcomplexOf R U).shortExact.exact_middle n)
  intro x
  have h := Rel.inclusion_subspaceEquiv R U n ((Rel.subspaceHomologyEquiv R U n).symm x)
  simpa using h

/-- Exactness at `H_{n+1}(X, U; R)` in the long exact sequence of the pair `(X, U)`. -/
theorem pair_exact_right (U : Set X) (n : ℕ) :
    Exact ((subcomplexOf R U).quotientMap.homologyMap (n + 1))
      (pairConnectingMap R U n) := by
  refine exact_of_linearEquiv (LinearEquiv.refl R _) (LinearEquiv.refl R _)
    (Rel.subspaceHomologyEquiv R U n).symm (fun _ ↦ rfl) (fun _ ↦ rfl)
    ((subcomplexOf R U).shortExact.exact_right n)

/-- Exactness at `H_n(↥U; R)` in the long exact sequence of the pair `(X, U)`. -/
theorem pair_exact_left (U : Set X) (n : ℕ) :
    Exact (pairConnectingMap R U n) (Homology.inducedLinearMap R (incl U) n) := by
  refine exact_of_linearEquiv (LinearEquiv.refl R _) (Rel.subspaceHomologyEquiv R U n).symm
    (LinearEquiv.refl R _) (fun _ ↦ rfl) ?_ ((subcomplexOf R U).shortExact.exact_left n)
  intro x
  have h := Rel.inclusion_subspaceEquiv R U n ((Rel.subspaceHomologyEquiv R U n).symm x)
  simpa using h

/-- Surjectivity of `H_0(X; R) → H_0(X, U; R)` at the bottom of the pair long exact sequence. -/
theorem pair_surjective_zero (U : Set X) :
    Surjective ((subcomplexOf R U).quotientMap.homologyMap 0) :=
  (subcomplexOf R U).shortExact.surjective_zero

/-- **Naturality of the topological pair connecting map** for any continuous map of pairs
`f : (X, U) → (Y, V)`. -/
theorem pairConnectingMap_natural {Y : Type*} [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (f : C(X, Y)) (hf : MapsTo f U V) (n : ℕ) :
    (pairConnectingMap R V n).comp ((Rel.inducedRelativeMap R U V f hf).homologyMap (n + 1)) =
      (Homology.inducedLinearMap R (Rel.restrictMap U V f hf) n).comp
        (pairConnectingMap R U n) := by
  apply LinearMap.ext
  intro z
  apply (Rel.subspaceHomologyEquiv R V n).injective
  have hnat := (subcomplexOf R U).shortExact.connecting_natural (subcomplexOf R V).shortExact
    (a := Subcomplex.mapSubcomplex (A := subcomplexOf R U) (F := subcomplexOf R V)
      (f := inducedMap R f) (pushforward_support R f hf))
    (b := inducedMap R f)
    (c := Rel.inducedRelativeMap R U V f hf)
    (Subcomplex.first (pushforward_support R f hf))
    (Subcomplex.quotient_commutes (pushforward_support R f hf)) n
  have hsub := subspaceHomologyEquiv_natural R U V f hf n (pairConnectingMap R U n z)
  have hpairU : Rel.subspaceHomologyEquiv R U n (pairConnectingMap R U n z) =
      (subcomplexOf R U).shortExact.connectingMap n z :=
    (Rel.subspaceHomologyEquiv R U n).apply_symm_apply _
  have hpairV : Rel.subspaceHomologyEquiv R V n
      (pairConnectingMap R V n ((Rel.inducedRelativeMap R U V f hf).homologyMap (n + 1) z)) =
      (subcomplexOf R V).shortExact.connectingMap n
        ((Rel.inducedRelativeMap R U V f hf).homologyMap (n + 1) z) :=
    (Rel.subspaceHomologyEquiv R V n).apply_symm_apply _
  calc
    Rel.subspaceHomologyEquiv R V n
        ((pairConnectingMap R V n) ((Rel.inducedRelativeMap R U V f hf).homologyMap (n + 1) z))
      = (subcomplexOf R V).shortExact.connectingMap n
          ((Rel.inducedRelativeMap R U V f hf).homologyMap (n + 1) z) := hpairV
    _ = (Subcomplex.mapSubcomplex (A := subcomplexOf R U) (F := subcomplexOf R V)
          (f := inducedMap R f) (pushforward_support R f hf)).homologyMap n
          ((subcomplexOf R U).shortExact.connectingMap n z) := DFunLike.congr_fun hnat z
    _ = (Subcomplex.mapSubcomplex (A := subcomplexOf R U) (F := subcomplexOf R V)
          (f := inducedMap R f) (pushforward_support R f hf)).homologyMap n
          (Rel.subspaceHomologyEquiv R U n (pairConnectingMap R U n z)) := by rw [hpairU]
    _ = Rel.subspaceHomologyEquiv R V n
          (Homology.inducedLinearMap R (Rel.restrictMap U V f hf) n
            (pairConnectingMap R U n z)) := hsub

/-- Inclusion `incl U : ↥U → X` is a quasi-isomorphism iff all relative homology groups
`H_n(X, U; R)` vanish. -/
theorem inclusion_isQuasiIso_iff_relative_acyclic (U : Set X) :
    (inducedMap R (incl U)).IsQuasiIso ↔ ∀ n, Subsingleton (Rel.relativeHomology R U n) := by
  rw [← (subcomplexOf R U).shortExact.quasiIso_iff_acyclic]
  constructor
  · intro h n
    have hcomp : ((subcomplexOf R U).inclusion.homologyMap n).comp
        ((subspaceMap R U).homologyMap n) = (inducedMap R (incl U)).homologyMap n := by
      rw [← ChainMap.homologyMap_comp, take_site]
    have hbij : Bijective (((subcomplexOf R U).inclusion.homologyMap n).comp
        ((subspaceMap R U).homologyMap n)) := hcomp.symm ▸ h n
    constructor
    · intro x y hxy
      obtain ⟨u, rfl⟩ := (q_on R U n).2 x
      obtain ⟨v, rfl⟩ := (q_on R U n).2 y
      exact congrArg _ (hbij.1 hxy)
    · intro z
      obtain ⟨u, rfl⟩ := hbij.2 z
      exact ⟨(subspaceMap R U).homologyMap n u, rfl⟩
  · intro h
    rw [← take_site R U]
    exact ChainMap.comp_quasi _ _ (q_on R U) h

/-- Quotienting by a contractible subspace `U` induces a canonical isomorphism
`H_{n+1}(X; R) ≃ₗ[R] H_{n+1}(X, U; R)` in every positive degree. -/
def quotientHomologyEquivOfContractible (U : Set X) [ContractibleSpace ↥U] (n : ℕ) :
    Homology R X (n + 1) ≃ₗ[R] Rel.relativeHomology R U (n + 1) :=
  LinearEquiv.ofBijective ((subcomplexOf R U).quotientMap.homologyMap (n + 1))
    (Rel.bijective_proj_positive_degree R U n)

end TopologicalPairLES

section ExcisionIsomorphisms

variable (R : Type*) [CommRing R]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Excision linear equivalence for an open embedding `f : X → Y` and open `V ⊆ Y` covering `Y`. -/
def openEmbeddingExcisionEquiv {V : Set Y} (f : C(X, Y))
    (hV : IsOpen V) (hf : IsOpenEmbedding f) (hcov : range f ∪ V = univ) (n : ℕ) :
    Rel.relativeHomology R (f ⁻¹' V) n ≃ₗ[R] Rel.relativeHomology R V n :=
  (Rel.inducedRelativeMap R (f ⁻¹' V) V f (fun _ h ↦ h)).homologyEquiv
    (Rel.excision R f hV hf hcov) n

/-- Open-cover excision isomorphism: for open sets `U, V ⊆ X` with `U ∪ V = univ`,
`H_n(U, incl U ⁻¹' V; R) ≃ₗ[R] H_n(X, V; R)`. -/
def openCoverExcisionEquiv {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (n : ℕ) :
    Rel.relativeHomology R ((incl U) ⁻¹' V) n ≃ₗ[R] Rel.relativeHomology R V n :=
  openEmbeddingExcisionEquiv R (incl U) hV hU.isOpenEmbedding_subtypeVal
    (by
      have hrange : range (incl U) = U := Subtype.range_coe_subtype
      rw [hrange, hUV]) n

/-- **Classical excision isomorphism**: if `Z ⊆ A ⊆ X` with `Z` closed and `A` open, then excising
`Z` induces a canonical isomorphism `H_n(X \ Z, (incl Zᶜ) ⁻¹' A; R) ≃ₗ[R] H_n(X, A; R)`. -/
def classicalExcisionEquiv {Z A : Set X} (hZ : IsClosed Z) (hA : IsOpen A)
    (hZA : Z ⊆ A) (n : ℕ) :
    Rel.relativeHomology R ((incl Zᶜ) ⁻¹' A) n ≃ₗ[R] Rel.relativeHomology R A n :=
  openCoverExcisionEquiv R hZ.isOpen_compl hA (by
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hx : x ∈ Z
    · exact Or.inr (hZA hx)
    · exact Or.inl hx) n

/-- Relative homology isomorphism induced by a homeomorphism `e : X ≃ₜ Y` for any open `V ⊆ Y`. -/
def homeoRelativeEquiv (e : X ≃ₜ Y) {V : Set Y} (hV : IsOpen V) (n : ℕ) :
    Rel.relativeHomology R (e ⁻¹' V) n ≃ₗ[R] Rel.relativeHomology R V n :=
  (Rel.inducedRelativeMap R (e ⁻¹' V) V (e : C(X, Y)) (fun _ h ↦ h)).homologyEquiv
    (Rel.homeo R V e hV) n

end ExcisionIsomorphisms

section TopologicalMayerVietoris

variable (R : Type*) [CommRing R]
variable {X : Type*} [TopologicalSpace X]

/-- Inclusion of `U ∩ V` into `U` as a continuous map. -/
def interInclLeft (U V : Set X) : C(↥(U ∩ V), ↥U) :=
  Rel.restrictMap (U ∩ V) U (ContinuousMap.id X) inter_subset_left

/-- Inclusion of `U ∩ V` into `V` as a continuous map. -/
def interInclRight (U V : Set X) : C(↥(U ∩ V), ↥V) :=
  Rel.restrictMap (U ∩ V) V (ContinuousMap.id X) inter_subset_right

/-- First map in the topological Mayer–Vietoris sequence:
`z ↦ (i_U* z, - i_V* z) : H_n(U ∩ V) → H_n(U) × H_n(V)`. -/
def mvInMap (U V : Set X) (n : ℕ) :
    Homology R ↥(U ∩ V) n →ₗ[R] Homology R ↥U n × Homology R ↥V n :=
  (Homology.inducedLinearMap R (interInclLeft U V) n).prod
    (-(Homology.inducedLinearMap R (interInclRight U V) n))

/-- Second map in the topological Mayer–Vietoris sequence:
`(x, y) ↦ j_U* x + j_V* y : H_n(U) × H_n(V) → H_n(X)`. -/
def mvOutMap (U V : Set X) (n : ℕ) :
    Homology R ↥U n × Homology R ↥V n →ₗ[R] Homology R X n :=
  (Homology.inducedLinearMap R (incl U) n).coprod
    (Homology.inducedLinearMap R (incl V) n)

/-- Formula for `mvInMap`. -/
theorem mvInMap_apply (U V : Set X) (n : ℕ) (z : Homology R ↥(U ∩ V) n) :
    mvInMap R U V n z =
      (Homology.inducedLinearMap R (interInclLeft U V) n z,
        -Homology.inducedLinearMap R (interInclRight U V) n z) :=
  rfl

/-- Formula for `mvOutMap`. -/
theorem mvOutMap_apply (U V : Set X) (n : ℕ) (x : Homology R ↥U n) (y : Homology R ↥V n) :
    mvOutMap R U V n (x, y) =
      Homology.inducedLinearMap R (incl U) n x + Homology.inducedLinearMap R (incl V) n y :=
  rfl

/-- Composite homology equivalence
`H_n(U ∩ V) ≃ₗ[R] (subcomplexOf U ⊓ subcomplexOf V).complex.H n`. -/
def mvInterEquiv (U V : Set X) (n : ℕ) :
    Homology R ↥(U ∩ V) n ≃ₗ[R]
      ((subcomplexOf R U ⊓ subcomplexOf R V : Subcomplex (singularComplex R X)).complex.H n) :=
  (Rel.subspaceHomologyEquiv R (U ∩ V) n).trans
    ((Excision.intersectionChainMap R U V).homologyEquiv (Excision.quasi_merge R U V) n)

/-- Composite homology equivalence
`H_n(U) × H_n(V) ≃ₗ[R] (prodComplex (subcomplexOf U).complex (subcomplexOf V).complex).H n`. -/
def mvProdEquiv (U V : Set X) (n : ℕ) :
    (Homology R ↥U n × Homology R ↥V n) ≃ₗ[R]
      (DirectSum.prodComplex (subcomplexOf R U).complex (subcomplexOf R V).complex).H n :=
  (LinearEquiv.prodCongr (Rel.subspaceHomologyEquiv R U n)
    (Rel.subspaceHomologyEquiv R V n)).trans
    (DirectSum.homologyProdEquiv (subcomplexOf R U).complex (subcomplexOf R V).complex n).symm

/-- Topological Mayer–Vietoris connecting homomorphism `∂_MV : H_{n+1}(X; R) →ₗ[R] H_n(U ∩ V; R)`
for an open cover `U ∪ V = univ`. -/
def mvConnectingMap {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) :
    Homology R X (n + 1) →ₗ[R] Homology R ↥(U ∩ V) n :=
  ((mvInterEquiv R U V n).symm.toLinearMap.comp
    ((Subcomplex.shortExact_union (subcomplexOf R U) (subcomplexOf R V)).connectingMap n)).comp
    (Excision.smallChainEquiv R hU hV hUV (n + 1)).symm.toLinearMap

private theorem mv_in_comm (U V : Set X) (n : ℕ) (z : Homology R ↥(U ∩ V) n) :
    mvProdEquiv R U V n (mvInMap R U V n z) =
      (Subcomplex.diagonalChainMap (subcomplexOf R U) (subcomplexOf R V)).homologyMap n
        (mvInterEquiv R U V n z) := by
  let A := subcomplexOf R U
  let B := subcomplexOf R V
  apply (DirectSum.homologyProdEquiv A.complex B.complex n).injective
  rw [Subcomplex.d_pair A B n]
  dsimp only [mvProdEquiv]
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change (Rel.subspaceHomologyEquiv R U n (Homology.inducedLinearMap R (interInclLeft U V) n z),
      Rel.subspaceHomologyEquiv R V n (-(Homology.inducedLinearMap R (interInclRight U V) n z))) =
    ((Subcomplex.interLeft A B).homologyMap n (mvInterEquiv R U V n z),
      -((Subcomplex.interRight A B).homologyMap n (mvInterEquiv R U V n z)))
  have hleft :
      (Subcomplex.interLeft A B).comp (Excision.intersectionChainMap R U V) =
        Subcomplex.mapSubcomplex (A := subcomplexOf R (U ∩ V)) (F := A)
          (f := inducedMap R (ContinuousMap.id X))
          (pushforward_support R (ContinuousMap.id X) inter_subset_left) := by
    apply ChainMap.ext
    funext m
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change x.val = pushforward R (ContinuousMap.id X) m x.val
    exact (pushforward_id R m x.val).symm
  have hright :
      (Subcomplex.interRight A B).comp (Excision.intersectionChainMap R U V) =
        Subcomplex.mapSubcomplex (A := subcomplexOf R (U ∩ V)) (F := B)
          (f := inducedMap R (ContinuousMap.id X))
          (pushforward_support R (ContinuousMap.id X) inter_subset_right) := by
    apply ChainMap.ext
    funext m
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change x.val = pushforward R (ContinuousMap.id X) m x.val
    exact (pushforward_id R m x.val).symm
  refine Prod.ext ?_ ?_
  · dsimp only [interInclLeft]
    have hnatL := subspaceHomologyEquiv_natural R (U ∩ V) U (ContinuousMap.id X)
      inter_subset_left n z
    rw [← hnatL]
    change (Subcomplex.mapSubcomplex _).homologyMap n (Rel.subspaceHomologyEquiv R (U ∩ V) n z) =
      (Subcomplex.interLeft A B).homologyMap n
        ((Excision.intersectionChainMap R U V).homologyMap n
          (Rel.subspaceHomologyEquiv R (U ∩ V) n z))
    rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, hleft]
  · dsimp only [interInclRight]
    rw [map_neg]
    congr 1
    have hnatR := subspaceHomologyEquiv_natural R (U ∩ V) V (ContinuousMap.id X)
      inter_subset_right n z
    rw [← hnatR]
    change (Subcomplex.mapSubcomplex _).homologyMap n (Rel.subspaceHomologyEquiv R (U ∩ V) n z) =
      (Subcomplex.interRight A B).homologyMap n
        ((Excision.intersectionChainMap R U V).homologyMap n
          (Rel.subspaceHomologyEquiv R (U ∩ V) n z))
    rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, hright]

private theorem mv_out_comm {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (n : ℕ) (p : Homology R ↥U n × Homology R ↥V n) :
    Excision.smallChainEquiv R hU hV hUV n
        ((Subcomplex.addMap (subcomplexOf R U) (subcomplexOf R V)).homologyMap n
          (mvProdEquiv R U V n p)) =
      mvOutMap R U V n p := by
  rcases p with ⟨x, y⟩
  let A := subcomplexOf R U
  let B := subcomplexOf R V
  change (A ⊔ B).inclusion.homologyMap n
      ((Subcomplex.addMap A B).homologyMap n
        ((DirectSum.homologyProdEquiv A.complex B.complex n).symm
          (Rel.subspaceHomologyEquiv R U n x, Rel.subspaceHomologyEquiv R V n y))) =
    Homology.inducedLinearMap R (incl U) n x + Homology.inducedLinearMap R (incl V) n y
  rw [Subcomplex.t_pair A B n, map_add]
  have hA : (A ⊔ B).inclusion.comp (Subcomplex.inclusionOfLE (A := A) (B := A ⊔ B) le_sup_left) =
      A.inclusion := rfl
  have hB : (A ⊔ B).inclusion.comp (Subcomplex.inclusionOfLE (A := B) (B := A ⊔ B) le_sup_right) =
      B.inclusion := rfl
  have h1 : (A ⊔ B).inclusion.homologyMap n
      ((Subcomplex.inclusionOfLE (A := A) (B := A ⊔ B) le_sup_left).homologyMap n
        (Rel.subspaceHomologyEquiv R U n x)) = Homology.inducedLinearMap R (incl U) n x := by
    rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, hA, Rel.inclusion_subspaceEquiv]
  have h2 : (A ⊔ B).inclusion.homologyMap n
      ((Subcomplex.inclusionOfLE (A := B) (B := A ⊔ B) le_sup_right).homologyMap n
        (Rel.subspaceHomologyEquiv R V n y)) = Homology.inducedLinearMap R (incl V) n y := by
    rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, hB, Rel.inclusion_subspaceEquiv]
  rw [h1, h2]

/-- **Mayer–Vietoris exactness at `H_n(U) × H_n(V)`** for any open cover `U ∪ V = univ`. -/
theorem mv_exact_middle {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (n : ℕ) :
    Exact (mvInMap R U V n) (mvOutMap R U V n) := by
  refine exact_of_linearEquiv (mvInterEquiv R U V n).symm (mvProdEquiv R U V n).symm
    (Excision.smallChainEquiv R hU hV hUV n) ?_ ?_
    ((Subcomplex.shortExact_union (subcomplexOf R U) (subcomplexOf R V)).exact_middle n)
  · intro z
    apply (mvProdEquiv R U V n).injective
    rw [LinearEquiv.apply_symm_apply, mv_in_comm, LinearEquiv.apply_symm_apply]
  · intro p
    have h := mv_out_comm R hU hV hUV n ((mvProdEquiv R U V n).symm p)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h

/-- **Mayer–Vietoris exactness at `H_{n+1}(X)`** for any open cover `U ∪ V = univ`. -/
theorem mv_exact_right {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (n : ℕ) :
    Exact (mvOutMap R U V (n + 1)) (mvConnectingMap R hU hV hUV n) := by
  refine exact_of_linearEquiv (mvProdEquiv R U V (n + 1)).symm
    (Excision.smallChainEquiv R hU hV hUV (n + 1)) (mvInterEquiv R U V n).symm ?_ ?_
    ((Subcomplex.shortExact_union (subcomplexOf R U) (subcomplexOf R V)).exact_right n)
  · intro p
    have h := mv_out_comm R hU hV hUV (n + 1) ((mvProdEquiv R U V (n + 1)).symm p)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h
  · intro y
    change (mvInterEquiv R U V n).symm
        ((Subcomplex.shortExact_union (subcomplexOf R U) (subcomplexOf R V)).connectingMap n y) =
      (mvInterEquiv R U V n).symm
        ((Subcomplex.shortExact_union (subcomplexOf R U) (subcomplexOf R V)).connectingMap n
          ((Excision.smallChainEquiv R hU hV hUV (n + 1)).symm
            (Excision.smallChainEquiv R hU hV hUV (n + 1) y)))
    rw [LinearEquiv.symm_apply_apply]

/-- **Mayer–Vietoris exactness at `H_n(U ∩ V)`** for any open cover `U ∪ V = univ`. -/
theorem mv_exact_left {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (n : ℕ) :
    Exact (mvConnectingMap R hU hV hUV n) (mvInMap R U V n) := by
  refine exact_of_linearEquiv (Excision.smallChainEquiv R hU hV hUV (n + 1))
    (mvInterEquiv R U V n).symm (mvProdEquiv R U V n).symm ?_ ?_
    ((Subcomplex.shortExact_union (subcomplexOf R U) (subcomplexOf R V)).exact_left n)
  · intro y
    change (mvInterEquiv R U V n).symm
        ((Subcomplex.shortExact_union (subcomplexOf R U) (subcomplexOf R V)).connectingMap n y) =
      (mvInterEquiv R U V n).symm
        ((Subcomplex.shortExact_union (subcomplexOf R U) (subcomplexOf R V)).connectingMap n
          ((Excision.smallChainEquiv R hU hV hUV (n + 1)).symm
            (Excision.smallChainEquiv R hU hV hUV (n + 1) y)))
    rw [LinearEquiv.symm_apply_apply]
  · intro z
    apply (mvProdEquiv R U V n).injective
    rw [LinearEquiv.apply_symm_apply, mv_in_comm, LinearEquiv.apply_symm_apply]

/-- **Mayer–Vietoris surjectivity in degree 0**: `H_0(U) × H_0(V) → H_0(X)` is surjective. -/
theorem mv_surjective_zero {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) :
    Surjective (mvOutMap R U V 0) := by
  refine surjective_of_linearEquiv (mvProdEquiv R U V 0).symm
    (Excision.smallChainEquiv R hU hV hUV 0) ?_
    ((Subcomplex.shortExact_union (subcomplexOf R U) (subcomplexOf R V)).surjective_zero)
  intro p
  have h := mv_out_comm R hU hV hUV 0 ((mvProdEquiv R U V 0).symm p)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

/-- **Contractible open cover suspension isomorphism**: if `U` and `V` are contractible open sets
covering `X`, then the Mayer–Vietoris connecting map gives a canonical isomorphism
`H_{n+2}(X; R) ≃ₗ[R] H_{n+1}(U ∩ V; R)` for every `n`. -/
def mvSuspensionEquiv {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [ContractibleSpace ↥U] [ContractibleSpace ↥V] (n : ℕ) :
    Homology R X (n + 2) ≃ₗ[R] Homology R ↥(U ∩ V) (n + 1) :=
  LinearEquiv.ofBijective (mvConnectingMap R hU hV hUV (n + 1)) (by
    have : Subsingleton (Homology R ↥U (n + 2)) := vanishes_of_contractible R (n + 1)
    have : Subsingleton (Homology R ↥V (n + 2)) := vanishes_of_contractible R (n + 1)
    have : Subsingleton (Homology R ↥U (n + 1)) := vanishes_of_contractible R n
    have : Subsingleton (Homology R ↥V (n + 1)) := vanishes_of_contractible R n
    exact ⟨Rank.injective_of_exact (mv_exact_right R hU hV hUV (n + 1)),
      Rank.surjective_of_exact (mv_exact_left R hU hV hUV (n + 1))⟩)

/-- For a disjoint open cover `U ∪ V = univ`, `mvOutMap` agrees with
`Excision.disjointUnionEquiv`. -/
theorem mvOutMap_eq_disjointUnionEquiv {U V : Set X} (hdisj : Disjoint U V)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ)
    (p : Homology R ↥U n × Homology R ↥V n) :
    Excision.disjointUnionEquiv R hdisj hU hV hUV n p = mvOutMap R U V n p := by
  rcases p with ⟨x, y⟩
  exact Excision.disjointUnionEquiv_apply R hdisj hU hV hUV n x y

end TopologicalMayerVietoris

/-- **Package 4 (`ExactSequence`, `RelativeHomology`, `Excision`, `MayerVietoris`)**:
Unified long exact sequence, relative homology, small-chains & open-cover excision, and
Mayer–Vietoris / disjoint-union homology equivalence package for a binary open cover
`U ∪ V = univ` of `X`. -/
structure ExactSequenceExcisionMayerVietorisPackage.{u, v} (R : Type u) [CommRing R] (X : Type v)
    [TopologicalSpace X] (U V : Set X) where
  /-- `U` is open in `X`. -/
  open_U : IsOpen U
  /-- `V` is open in `X`. -/
  open_V : IsOpen V
  /-- `U` and `V` cover `X`. -/
  cover_eq_univ : U ∪ V = univ
  /-- Naturality of connecting maps for any morphism of short exact sequences of chain complexes. -/
  connecting_nat : ∀ {A B C A' B' C' : ChainComplex.{max u v} R}
    {f : ChainMap A B} {g : ChainMap B C} {f' : ChainMap A' B'} {g' : ChainMap B' C'}
    (s : ShortExact f g) (t : ShortExact f' g')
    {a : ChainMap A A'} {b : ChainMap B B'} {c : ChainMap C C'},
    f'.comp a = b.comp f → g'.comp b = c.comp g → ∀ n,
      (t.connectingMap n).comp (c.homologyMap (n + 1)) =
        (a.homologyMap n).comp (s.connectingMap n)
  /-- Acyclicity characterization of quasi-isomorphisms in a short exact sequence. -/
  quasiIso_acyclic_iff : ∀ {A B C : ChainComplex.{max u v} R}
    {f : ChainMap A B} {g : ChainMap B C}
    (_ : ShortExact f g), f.IsQuasiIso ↔ ∀ n, Subsingleton (C.H n)
  /-- Subspace homology equivalence for `U`. -/
  subspaceEquivU : ∀ n, Homology R ↥U n ≃ₗ[R] (subcomplexOf R U).complex.H n
  /-- Subspace homology equivalence for `V`. -/
  subspaceEquivV : ∀ n, Homology R ↥V n ≃ₗ[R] (subcomplexOf R V).complex.H n
  /-- Small-chains inclusion into `U ∪ V`-chains is a quasi-isomorphism (`Excision.quasi_all`). -/
  small_union_quasiIso : (Subcomplex.inclusionOfLE (Excision.le_deck R U V)).IsQuasiIso
  /-- Small-chains inclusion into all singular chains is a quasi-isomorphism
  (`Excision.quasi_un`). -/
  cover_inclusion_quasiIso : (Excision.coverComplex R U V).inclusion.IsQuasiIso
  /-- Open-cover excision isomorphism `H_n(U, incl U ⁻¹' V) ≃ₗ[R] H_n(X, V)`. -/
  excisionUV : ∀ n, Rel.relativeHomology R ((incl U) ⁻¹' V) n ≃ₗ[R] Rel.relativeHomology R V n
  /-- Symmetric open-cover excision isomorphism `H_n(V, incl V ⁻¹' U) ≃ₗ[R] H_n(X, U)`. -/
  excisionVU : ∀ n, Rel.relativeHomology R ((incl V) ⁻¹' U) n ≃ₗ[R] Rel.relativeHomology R U n
  /-- Direct-sum homology product equivalence for `subcomplexOf U` and `subcomplexOf V`. -/
  prodHomologyEquiv : ∀ n,
    (DirectSum.prodComplex (subcomplexOf R U).complex (subcomplexOf R V).complex).H n ≃ₗ[R]
      (subcomplexOf R U).complex.H n × (subcomplexOf R V).complex.H n
  /-- Intersection merge quasi-isomorphism (`Excision.quasi_merge`). -/
  intersection_quasiIso : (Excision.intersectionChainMap R U V).IsQuasiIso
  /-- Topological Mayer–Vietoris exactness at `H_n(U) × H_n(V)`. -/
  mv_middle : ∀ n, Exact (mvInMap R U V n) (mvOutMap R U V n)
  /-- Topological Mayer–Vietoris exactness at `H_{n+1}(X)`. -/
  mv_right : ∀ n, Exact (mvOutMap R U V (n + 1)) (mvConnectingMap R open_U open_V cover_eq_univ n)
  /-- Topological Mayer–Vietoris exactness at `H_n(U ∩ V)`. -/
  mv_left : ∀ n, Exact (mvConnectingMap R open_U open_V cover_eq_univ n) (mvInMap R U V n)
  /-- Topological Mayer–Vietoris surjectivity at `H_0(X)`. -/
  mv_surj_zero : Surjective (mvOutMap R U V 0)
  /-- Disjoint-union decomposition whenever `Disjoint U V`. -/
  disjointEquiv : Disjoint U V → ∀ n,
    (Homology R ↥U n × Homology R ↥V n) ≃ₗ[R] Homology R X n

namespace ExactSequenceExcisionMayerVietorisPackage

variable (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X] {U V : Set X}

/-- Canonical construction of `ExactSequenceExcisionMayerVietorisPackage` for any binary open
cover `U ∪ V = univ`. -/
def build (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) :
    ExactSequenceExcisionMayerVietorisPackage R X U V where
  open_U := hU
  open_V := hV
  cover_eq_univ := hUV
  connecting_nat := by
    intro _ _ _ _ _ _ _ _ _ _ s t _ _ _ hk hl n
    exact s.connecting_natural t hk hl n
  quasiIso_acyclic_iff := fun s ↦ s.quasiIso_iff_acyclic
  subspaceEquivU n := Rel.subspaceHomologyEquiv R U n
  subspaceEquivV n := Rel.subspaceHomologyEquiv R V n
  small_union_quasiIso := Excision.quasi_all R hU hV
  cover_inclusion_quasiIso := Excision.quasi_un R hU hV hUV
  excisionUV n := openCoverExcisionEquiv R hU hV hUV n
  excisionVU n := openCoverExcisionEquiv R hV hU (union_comm U V ▸ hUV) n
  prodHomologyEquiv n :=
    DirectSum.homologyProdEquiv (subcomplexOf R U).complex (subcomplexOf R V).complex n
  intersection_quasiIso := Excision.quasi_merge R U V
  mv_middle n := mv_exact_middle R hU hV hUV n
  mv_right n := mv_exact_right R hU hV hUV n
  mv_left n := mv_exact_left R hU hV hUV n
  mv_surj_zero := mv_surjective_zero R hU hV hUV
  disjointEquiv hdisj n := Excision.disjointUnionEquiv R hdisj hU hV hUV n

variable {R X}

/-- Full pair long exact sequence for `(X, U)`. -/
theorem pair_les_U (n : ℕ) :
    Exact (Homology.inducedLinearMap R (incl U) n) ((subcomplexOf R U).quotientMap.homologyMap n) ∧
      Exact ((subcomplexOf R U).quotientMap.homologyMap (n + 1)) (pairConnectingMap R U n) ∧
      Exact (pairConnectingMap R U n) (Homology.inducedLinearMap R (incl U) n) ∧
      Surjective ((subcomplexOf R U).quotientMap.homologyMap 0) :=
  ⟨pair_exact_middle R U n, pair_exact_right R U n, pair_exact_left R U n,
    pair_surjective_zero R U⟩

/-- Full pair long exact sequence for `(X, V)`. -/
theorem pair_les_V (n : ℕ) :
    Exact (Homology.inducedLinearMap R (incl V) n) ((subcomplexOf R V).quotientMap.homologyMap n) ∧
      Exact ((subcomplexOf R V).quotientMap.homologyMap (n + 1)) (pairConnectingMap R V n) ∧
      Exact (pairConnectingMap R V n) (Homology.inducedLinearMap R (incl V) n) ∧
      Surjective ((subcomplexOf R V).quotientMap.homologyMap 0) :=
  ⟨pair_exact_middle R V n, pair_exact_right R V n, pair_exact_left R V n,
    pair_surjective_zero R V⟩

/-- Disjoint-union evaluation formula matching `Excision.disjointUnionEquiv_apply`. -/
theorem disjoint_equiv_apply (P : ExactSequenceExcisionMayerVietorisPackage R X U V)
    (hdisj : Disjoint U V) (n : ℕ)
    (x : Homology R ↥U n) (y : Homology R ↥V n) :
    Excision.disjointUnionEquiv R hdisj P.open_U P.open_V P.cover_eq_univ n (x, y) =
      Homology.inducedLinearMap R (incl U) n x + Homology.inducedLinearMap R (incl V) n y :=
  Excision.disjointUnionEquiv_apply R hdisj P.open_U P.open_V P.cover_eq_univ n x y

/-- When `U` is contractible, combining pair LES with excision identifies
`H_{n+1}(X; R) ≃ₗ[R] H_{n+1}(V, incl V ⁻¹' U; R)`. -/
def positiveHomologyEquivExcised (P : ExactSequenceExcisionMayerVietorisPackage R X U V)
    [ContractibleSpace ↥U] (n : ℕ) :
    Homology R X (n + 1) ≃ₗ[R] Rel.relativeHomology R ((incl V) ⁻¹' U) (n + 1) :=
  (quotientHomologyEquivOfContractible R U n).trans (P.excisionVU (n + 1)).symm

/-- When `X` is contractible, combining `Rel.connectingEquiv` with excision identifies
`H_{n+2}(U, incl U ⁻¹' V; R) ≃ₗ[R] H_{n+1}(↥V; R)`. -/
def excisedConnectingEquiv (P : ExactSequenceExcisionMayerVietorisPackage R X U V)
    [ContractibleSpace X] (n : ℕ) :
    Rel.relativeHomology R ((incl U) ⁻¹' V) (n + 2) ≃ₗ[R] Homology R ↥V (n + 1) :=
  (P.excisionUV (n + 2)).trans (Rel.connectingEquiv R V n)

end ExactSequenceExcisionMayerVietorisPackage

end ExactSequenceExcisionAndMayerVietoris

/-!
## Section 5: Master Unifying Assembly & Cross-Package Theorems
-/

section MasterAssembly

/-- **Master Unifying Singular Homology & Excision Assembly**:
Connects all four packages (`SingularChainFunctorSubcomplexPackage`,
`HomotopyInvarianceContractibilityPackage`, `BarycentricSubdivisionMeshPackage`, and
`ExactSequenceExcisionMayerVietorisPackage`) across all fifteen leaves of
`ExoticS4/Lib/HomotopySphere/SingularChains/` for any commutative ring `R` and binary open cover
`U ∪ V = univ` of a topological space `X`. -/
structure SingularHomologyExcisionMasterAssembly.{u, v} (R : Type u) [CommRing R] (X : Type v)
    [TopologicalSpace X] (U V : Set X) where
  /-- Package 1a: functoriality, subcomplexes, supports, and relative maps for `(X, U)`. -/
  functorSubcomplexU : SingularChainFunctorSubcomplexPackage R X U
  /-- Package 1b: functoriality, subcomplexes, supports, and relative maps for `(X, V)`. -/
  functorSubcomplexV : SingularChainFunctorSubcomplexPackage R X V
  /-- Package 2: acyclic models, cone contraction, prism homotopy invariance, and low degrees. -/
  homotopyContractibility : HomotopyInvarianceContractibilityPackage R X
  /-- Package 3: barycentric cone contraction, iterated subdivision, and exponential mesh decay. -/
  barycentricMesh : BarycentricSubdivisionMeshPackage R X
  /-- Package 4: long exact sequences, small-chains excision, Mayer–Vietoris, and disjoint sums. -/
  exactExcisionMV : ExactSequenceExcisionMayerVietorisPackage R X U V

namespace SingularHomologyExcisionMasterAssembly

variable (R : Type*) [CommRing R] (X : Type*) [TopologicalSpace X] {U V : Set X}

/-- Canonical constructor assembling all fifteen singular-chain leaf modules for any ring `R`
and binary open cover `U ∪ V = univ` of `X`. -/
def build (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) :
    SingularHomologyExcisionMasterAssembly R X U V where
  functorSubcomplexU := SingularChainFunctorSubcomplexPackage.build R X U
  functorSubcomplexV := SingularChainFunctorSubcomplexPackage.build R X V
  homotopyContractibility := HomotopyInvarianceContractibilityPackage.build R X
  barycentricMesh := BarycentricSubdivisionMeshPackage.build R X
  exactExcisionMV := ExactSequenceExcisionMayerVietorisPackage.build R X hU hV hUV

variable {R X}

/-- **Subdivision–Excision–Homology Coherence**:
Given `M : SingularHomologyExcisionMasterAssembly R X U V`, for every degree `n` and iteration
count `k`:
1. Iterated barycentric subdivision induces the identity on `H_n(X; R)`, `H_n(X, U; R)`, and
   `H_n(X, V; R)`.
2. Every singular `n`-chain `x` becomes subordinate to the open cover `{U, V}` after finitely
   many barycentric subdivisions, and every relative cycle mod `smallChains R U V` is homologous
   to a small chain.
3. The cover subcomplex inclusion `(coverComplex R U V).inclusion` is a quasi-isomorphism. -/
theorem subdivision_excision_coherence (M : SingularHomologyExcisionMasterAssembly R X U V)
    (k n : ℕ) :
    (iterateChainMap (X := X) R k).homologyMap n = LinearMap.id ∧
      (relativeIterateChainMap R U k).homologyMap n = LinearMap.id ∧
      (relativeIterateChainMap R V k).homologyMap n = LinearMap.id ∧
      (∀ x : Chains R X n,
        ∀ᶠ m in atTop, Subdivision.iterate R m n x ∈ Excision.smallChains R U V n) ∧
      (Excision.coverComplex R U V).inclusion.IsQuasiIso := by
  refine ⟨M.barycentricMesh.homology_eq_id k n,
    relativeIterateChainMap_homologyMap_eq_id R U k n,
    relativeIterateChainMap_homologyMap_eq_id R V k n,
    fun x ↦ BarycentricSubdivisionMeshPackage.eventually_small_of_open_cover
      M.exactExcisionMV.open_U M.exactExcisionMV.open_V x (by
        rw [Excision.chainsInUnion, M.exactExcisionMV.cover_eq_univ]
        exact mem_supportedIn_univ x),
    M.exactExcisionMV.cover_inclusion_quasiIso⟩

/-- **Homeomorphism & Homotopy Transport of Excision and Homology**:
Given `M : SingularHomologyExcisionMasterAssembly R X U V`, a homeomorphism `e : Y ≃ₜ X` induces
isomorphisms on absolute homology across all degrees, relative excision isomorphisms for both
open cover pieces `U` and `V`, and transports `M` back to the pulled-back open cover
`(e ⁻¹' U, e ⁻¹' V)`. -/
def transportAlongHomeomorph (M : SingularHomologyExcisionMasterAssembly R X U V)
    {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ X) :
    SingularHomologyExcisionMasterAssembly R Y (e ⁻¹' U) (e ⁻¹' V) :=
  build R Y (M.exactExcisionMV.open_U.preimage e.continuous)
    (M.exactExcisionMV.open_V.preimage e.continuous) (by
      rw [← preimage_union, M.exactExcisionMV.cover_eq_univ, preimage_univ])

/-- Absolute and relative homology equivalences accompanying a homeomorphism `e : Y ≃ₜ X`. -/
theorem homeomorph_excision_equivalences (M : SingularHomologyExcisionMasterAssembly R X U V)
    {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ X) (n : ℕ) :
    Nonempty (Homology R Y n ≃ₗ[R] Homology R X n) ∧
      Nonempty (Rel.relativeHomology R (e ⁻¹' U) n ≃ₗ[R] Rel.relativeHomology R U n) ∧
      Nonempty (Rel.relativeHomology R (e ⁻¹' V) n ≃ₗ[R] Rel.relativeHomology R V n) :=
  ⟨⟨Homology.homeomorphEquiv R e n⟩,
    ⟨homeoRelativeEquiv R e M.exactExcisionMV.open_U n⟩,
    ⟨homeoRelativeEquiv R e M.exactExcisionMV.open_V n⟩⟩

/-- **Contractible Open Cover Suspension & Excision Synthesis**:
Given `M : SingularHomologyExcisionMasterAssembly R X U V` with contractible open sets `U, V`,
every positive degree satisfies:
- `H_{n+2}(X; R) ≃ₗ[R] H_{n+1}(U ∩ V; R)` via Mayer–Vietoris suspension;
- `H_{n+1}(X; R) ≃ₗ[R] H_{n+1}(V, incl V ⁻¹' U; R)` via pair LES + excision;
- `H_{n+1}(X; R) ≃ₗ[R] H_{n+1}(U, incl U ⁻¹' V; R)` symmetrically. -/
theorem contractible_cover_synthesis (M : SingularHomologyExcisionMasterAssembly R X U V)
    [ContractibleSpace ↥U] [ContractibleSpace ↥V] (n : ℕ) :
    Nonempty (Homology R X (n + 2) ≃ₗ[R] Homology R ↥(U ∩ V) (n + 1)) ∧
      Nonempty (Homology R X (n + 1) ≃ₗ[R] Rel.relativeHomology R ((incl V) ⁻¹' U) (n + 1)) ∧
      Nonempty (Homology R X (n + 1) ≃ₗ[R] Rel.relativeHomology R ((incl U) ⁻¹' V) (n + 1)) :=
  ⟨⟨mvSuspensionEquiv R M.exactExcisionMV.open_U M.exactExcisionMV.open_V
      M.exactExcisionMV.cover_eq_univ n⟩,
    ⟨M.exactExcisionMV.positiveHomologyEquivExcised n⟩,
    ⟨(quotientHomologyEquivOfContractible R V n).trans
      (M.exactExcisionMV.excisionUV (n + 1)).symm⟩⟩

/-- **Contractible Cover with Contractible Overlap ⇒ Acyclic Space**:
Given `M : SingularHomologyExcisionMasterAssembly R X U V` with `U`, `V`, and `U ∩ V` all
contractible, `X` is acyclic in all positive degrees (`H_{n+1}(X; R) = 0`) and
`H_0(X; R) ≃ₗ[R] R`. -/
theorem acyclic_of_contractible_cover_and_overlap
    (M : SingularHomologyExcisionMasterAssembly R X U V)
    [ContractibleSpace ↥U] [ContractibleSpace ↥V] [ContractibleSpace ↥(U ∩ V)] :
    Nonempty (Homology R X 0 ≃ₗ[R] R) ∧ ∀ n, Subsingleton (Homology R X (n + 1)) := by
  have hpc : PathConnectedSpace X := by
    obtain ⟨w, hwU, hwV⟩ := Nonempty.some (inferInstance : Nonempty ↥(U ∩ V))
    refine ⟨⟨w⟩, fun x y ↦ ?_⟩
    have hjoin : ∀ z : X, Joined w z := by
      intro z
      have hz : z ∈ U ∪ V := M.exactExcisionMV.cover_eq_univ.symm ▸ mem_univ z
      rcases hz with hzU | hzV
      · obtain ⟨p⟩ := PathConnectedSpace.joined (⟨w, hwU⟩ : ↥U) ⟨z, hzU⟩
        exact ⟨p.map continuous_subtypeVal⟩
      · obtain ⟨p⟩ := PathConnectedSpace.joined (⟨w, hwV⟩ : ↥V) ⟨z, hzV⟩
        exact ⟨p.map continuous_subtypeVal⟩
    exact (hjoin x).symm.trans (hjoin y)
  refine ⟨⟨@Homology.degreeZeroEquiv R _ X _ hpc⟩, fun n ↦ ?_⟩
  cases n with
  | zero =>
    have : Subsingleton (Homology R ↥U 1) := vanishes_of_contractible R 0
    have : Subsingleton (Homology R ↥V 1) := vanishes_of_contractible R 0
    have hinj : Injective (mvConnectingMap R M.exactExcisionMV.open_U M.exactExcisionMV.open_V
        M.exactExcisionMV.cover_eq_univ 0) :=
      Rank.injective_of_exact (M.exactExcisionMV.mv_right 0)
    have hmvIn_inj : Injective (mvInMap R U V 0) := by
      intro a b hab
      have h1 : Homology.inducedLinearMap R (interInclLeft U V) 0 a =
          Homology.inducedLinearMap R (interInclLeft U V) 0 b := congrArg Prod.fst hab
      exact Homology.in_pc R (interInclLeft U V) h1
    have hconn_zero :
        mvConnectingMap R M.exactExcisionMV.open_U M.exactExcisionMV.open_V
          M.exactExcisionMV.cover_eq_univ 0 = 0 :=
      (LinearMap.injective_iff_eq_zero_of_exact (M.exactExcisionMV.mv_left 0)).mp hmvIn_inj
    refine ⟨fun a b ↦ hinj ?_⟩
    rw [hconn_zero]
    rfl
  | succ n =>
    have : Subsingleton (Homology R ↥(U ∩ V) (n + 1)) := vanishes_of_contractible R n
    exact (mvSuspensionEquiv R M.exactExcisionMV.open_U M.exactExcisionMV.open_V
      M.exactExcisionMV.cover_eq_univ n).injective.subsingleton

/-- **Disjoint Contractible Open Cover Splitting**:
Given `M : SingularHomologyExcisionMasterAssembly R X U V` with disjoint contractible open sets
`U, V`, `H_0(X; R) ≃ₗ[R] R × R` and `H_{n+1}(X; R) = 0` for all `n`. -/
theorem disjoint_contractible_cover_homology (M : SingularHomologyExcisionMasterAssembly R X U V)
    (hdisj : Disjoint U V) [ContractibleSpace ↥U] [ContractibleSpace ↥V] :
    Nonempty (Homology R X 0 ≃ₗ[R] R × R) ∧ ∀ n, Subsingleton (Homology R X (n + 1)) := by
  refine ⟨⟨(M.exactExcisionMV.disjointEquiv hdisj 0).symm.trans
    (LinearEquiv.prodCongr (Homology.degreeZeroEquiv R ↥U) (Homology.degreeZeroEquiv R ↥V))⟩,
    fun n ↦ ?_⟩
  have : Subsingleton (Homology R ↥U (n + 1)) := vanishes_of_contractible R n
  have : Subsingleton (Homology R ↥V (n + 1)) := vanishes_of_contractible R n
  exact (M.exactExcisionMV.disjointEquiv hdisj (n + 1)).symm.injective.subsingleton

end SingularHomologyExcisionMasterAssembly

/-- **Eilenberg–Steenrod Axiom Verification Bundle**:
Certifies all five classical axioms (Functoriality, Homotopy Invariance, Exactness, Excision,
and Dimension / Binary Additivity) for the singular homology theory assembled from all fifteen
leaf modules over a commutative ring `R`. -/
structure EilenbergSteenrodAxioms (R : Type*) [CommRing R] : Prop where
  /-- Functoriality: `id_* = id` and `(g ∘ f)_* = g_* ∘ f_*`. -/
  functoriality : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ),
    Homology.inducedLinearMap R (ContinuousMap.id X) n = LinearMap.id ∧
      Homology.inducedLinearMap R (g.comp f) n =
        (Homology.inducedLinearMap R g n).comp (Homology.inducedLinearMap R f n)
  /-- Homotopy axiom: homotopic continuous maps induce equal homology maps. -/
  homotopy : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)},
    ContinuousMap.Homotopic f g → ∀ n,
      Homology.inducedLinearMap R f n = Homology.inducedLinearMap R g n
  /-- Exactness axiom: every pair `(X, U)` has a natural long exact sequence. -/
  exactness : ∀ {X : Type} [TopologicalSpace X] (U : Set X) (n : ℕ),
    Exact (Homology.inducedLinearMap R (incl U) n) ((subcomplexOf R U).quotientMap.homologyMap n) ∧
      Exact ((subcomplexOf R U).quotientMap.homologyMap (n + 1)) (pairConnectingMap R U n) ∧
      Exact (pairConnectingMap R U n) (Homology.inducedLinearMap R (incl U) n) ∧
      Surjective ((subcomplexOf R U).quotientMap.homologyMap 0)
  /-- Excision axiom: excising a closed subset `Z` of an open set `A` induces an isomorphism
  `H_n(X \ Z, (incl Zᶜ) ⁻¹' A) ≃ₗ[R] H_n(X, A)`. -/
  excision : ∀ {X : Type} [TopologicalSpace X] {Z A : Set X},
    IsClosed Z → IsOpen A → Z ⊆ A → ∀ n,
      Nonempty (Rel.relativeHomology R ((incl Zᶜ) ⁻¹' A) n ≃ₗ[R] Rel.relativeHomology R A n)
  /-- Dimension axiom: `H_0(Unit; R) ≃ₗ[R] R` and `H_{n+1}(Unit; R) = 0`. -/
  dimension : Nonempty (Homology R Unit 0 ≃ₗ[R] R) ∧ ∀ n, Subsingleton (Homology R Unit (n + 1))
  /-- Binary additivity: a disjoint open cover `U ∪ V = univ` decomposes `H_n(X; R)` as
  `H_n(U; R) × H_n(V; R)`. -/
  binary_additivity : ∀ {X : Type} [TopologicalSpace X] {U V : Set X},
    Disjoint U V → IsOpen U → IsOpen V → U ∪ V = univ → ∀ n,
      Nonempty ((Homology R ↥U n × Homology R ↥V n) ≃ₗ[R] Homology R X n)

/-- **Master Eilenberg–Steenrod Theorem**:
For every commutative ring `R`, the assembled singular homology theory satisfies all
Eilenberg–Steenrod axioms (functoriality, homotopy invariance, exactness, excision, dimension,
and binary additivity). -/
theorem eilenbergSteenrodAxioms_holds (R : Type*) [CommRing R] : EilenbergSteenrodAxioms R where
  functoriality f g n := ⟨Homology.m_id R _ n, Homology.m_comp R f g n⟩
  homotopy h n := Homology.map_eq_of_homotopy R h n
  exactness U n := ⟨pair_exact_middle R U n, pair_exact_right R U n, pair_exact_left R U n,
    pair_surjective_zero R U⟩
  excision hZ hA hZA n := ⟨classicalExcisionEquiv R hZ hA hZA n⟩
  dimension := dimension_axiom_unit R
  binary_additivity hdisj hU hV hUV n := ⟨Excision.disjointUnionEquiv R hdisj hU hV hUV n⟩

end MasterAssembly

end ExoticS4.Paper.HomotopySphere.SingularHomologyExcisionAssembly
