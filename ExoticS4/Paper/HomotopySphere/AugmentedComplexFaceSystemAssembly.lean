/-
Augmented chain-complex algebra, subcomplexes, long exact sequences, direct sums, chain homotopies,
small-chain quasi-isomorphisms, Euler characteristic, concentrated homology, face-system complexes,
support subcomplexes, coefficient change, tuple chains, and hereditary tuple homotopies assembly
bridging all thirteen leaf modules of `ExoticS4/Lib/HomotopySphere/AugmentedComplex/` and
`ExoticS4/Lib/HomotopySphere/FaceSystem/`:
`Basic`, `Subcomplex`, `ExactSequence`, `DirectSum`, `Homotopy`, `SmallChains`,
`EulerCharacteristic`, `ConcentratedHomology`, `FaceSystem.Complex`, `FaceSystem.Support`,
`FaceSystem.CoefficientChange`, `FaceSystem.TupleChains`, and `FaceSystem.TupleHomotopy`.
-/
module

public import ExoticS4.Lib.HomotopySphere.AugmentedComplex.Basic
public import ExoticS4.Lib.HomotopySphere.AugmentedComplex.ConcentratedHomology
public import ExoticS4.Lib.HomotopySphere.AugmentedComplex.DirectSum
public import ExoticS4.Lib.HomotopySphere.AugmentedComplex.EulerCharacteristic
public import ExoticS4.Lib.HomotopySphere.AugmentedComplex.ExactSequence
public import ExoticS4.Lib.HomotopySphere.AugmentedComplex.Homotopy
public import ExoticS4.Lib.HomotopySphere.AugmentedComplex.SmallChains
public import ExoticS4.Lib.HomotopySphere.AugmentedComplex.Subcomplex
public import ExoticS4.Lib.HomotopySphere.FaceSystem.CoefficientChange
public import ExoticS4.Lib.HomotopySphere.FaceSystem.Complex
public import ExoticS4.Lib.HomotopySphere.FaceSystem.Support
public import ExoticS4.Lib.HomotopySphere.FaceSystem.TupleChains
public import ExoticS4.Lib.HomotopySphere.FaceSystem.TupleHomotopy

/-!
# Augmented Complex & Face System Unifying Assembly

This paper-layer module assembles and unifies all thirteen leaf modules under
`ExoticS4/Lib/HomotopySphere/AugmentedComplex/` and `ExoticS4/Lib/HomotopySphere/FaceSystem/`,
delivering the complete augmented chain-complex and semi-simplicial face-system homotopy interface:

1. **Augmented Complex Basics, Subcomplexes, Exact Sequences & Direct Sums**
   (`Basic`, `Subcomplex`, `ExactSequence`, `DirectSum`):
   develops the full additive category calculus on `AugmentedComplex` (composition, scalar action,
   negation, quasi-isomorphism functoriality), the bounded lattice of `Subcomplex`es with pullback
   and pushforward, pair and triple long exact sequences with natural connecting homomorphisms,
   all three five-lemma ladder directions, split direct-sum exactness, Mayer–Vietoris exactness
   and naturality, and the algebraic second isomorphism (excision) theorem for subcomplexes,
   bundled in `AugmentedComplexExactDirectSumPackage`.
2. **Chain Homotopy, Small-Chain Quasi-Isomorphisms, Euler Characteristic & Concentrated Homology**
   (`Homotopy`, `SmallChains`, `EulerCharacteristic`, `ConcentratedHomology`):
   builds full `ChainHomotopy` and `ChainHomotopyEquiv` calculus (including direct sums, subcomplex
   and quotient descent, and contractible complexes), proves transitivity and homotopy-retract
   criteria for `Subcomplex.Approximates` together with relative quotient quasi-isomorphisms,
   establishes `HasEulerCharacteristic` for `RankOneAt` complexes (`(-1)^n`), contractible
   complexes (`0`), subcomplex pairs, and Mayer–Vietoris unions (`χ(T+L) = χ(T) + χ(L) - χ(T∩L)`),
   and connects `RankOneAt` shifts to topological suspensions, bundled in
   `HomotopySmallChainsEulerConcentrationPackage`.
3. **Face-System Complexes, Support Subcomplexes & Coefficient Change**
   (`FaceSystem.Complex`, `FaceSystem.Support`, `FaceSystem.CoefficientChange`):
   packages morphisms and equivalences of `FaceSystem`s, proves the canonical isomorphism between
   cell-level sub-face-systems and `SupportedOn` subcomplexes, derives the complete `SupportedOn`
   lattice, Mayer–Vietoris, excision, small-chain, and Euler-characteristic laws, constructs the
   semilinear coefficient-change functor on homology (compatible with `SupportedOn` and
   `FaceSystem.map`), and lifts integral vanishing criteria from rational and modular vanishing
   to arbitrary face-closed support subcomplexes, bundled in `FaceSystemSupportCoefficientPackage`.
4. **Tuple Chains & Tuple Homotopies Package**
   (`FaceSystem.TupleChains`, `FaceSystem.TupleHomotopy`):
   establishes functoriality of `Tuple.push`, constructs the explicit contracting `ChainHomotopy`
   from `Tuple.cone` for nonempty types (yielding acyclicity and Euler characteristic `0`) and
   `RankOneAt 0` (Euler characteristic `1`) for empty types, develops vertex-set support
   subcomplexes `Tuple.supportedInSet`, proves naturality, subcomplex/quotient descent, and
   coefficient-change compatibility for hereditary `Tuple.Fill` homotopies, and deduces homotopy
   equivalence from degree-zero agreement, bundled in `TupleChainsHomotopyPackage`.
5. **Master Augmented-Complex & Face-System Unifying Assembly**:
   combines all four section packages into `AugmentedComplexFaceSystemMasterPackage`, proves
   cross-cutting theorems uniting all thirteen leaves, and certifies all ten core homological
   pillars in `AugmentedComplexFaceSystemAxiomVerification`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Paper.HomotopySphere.AugmentedComplexFaceSystemAssembly

open Set Function Filter LinearMap
open OAI.AlgebraicTopology
open OAI.AlgebraicTopology.AugmentedComplex
open OAI.AlgebraicTopology.AugmentedComplex.Subcomplex
open OAI.AlgebraicTopology.FaceSystem

/-!
## Section 1: Augmented Complex Basics, Subcomplexes, Exact Sequences & Direct Sums
-/

section BasicsSubcomplexExactDirectSum

section HomAlgebra

universe u v₁ v₂ v₃ v₄

variable {k : Type u} [CommRing k]
variable {A : AugmentedComplex.{u, v₁} k} {B : AugmentedComplex.{u, v₂} k}
variable {C : AugmentedComplex.{u, v₃} k} {D : AugmentedComplex.{u, v₄} k}

/-- Composition of augmented chain maps is associative. -/
theorem hom_compose_assoc (f : A.Hom B) (g : B.Hom C) (h : C.Hom D) :
    (f.compose g).compose h = f.compose (g.compose h) :=
  Hom.ext _ _ fun _ _ => rfl

/-- Left identity law for augmented chain map composition. -/
theorem hom_id_compose (f : A.Hom B) : (Hom.id A).compose f = f :=
  Hom.ext _ _ fun _ _ => rfl

/-- Right identity law for augmented chain map composition. -/
theorem hom_compose_id (f : A.Hom B) : f.compose (Hom.id B) = f :=
  Hom.ext _ _ fun _ _ => rfl

/-- Pre-composition with the zero chain map yields the zero chain map. -/
theorem hom_zero_compose (g : B.Hom C) : (Hom.zero : A.Hom B).compose g = Hom.zero :=
  Hom.ext _ _ fun _ _ => map_zero g.f

/-- Post-composition with the zero chain map yields the zero chain map. -/
theorem hom_compose_zero (f : A.Hom B) : f.compose (Hom.zero : B.Hom C) = Hom.zero :=
  Hom.ext _ _ fun _ _ => rfl

/-- Addition of augmented chain maps is commutative. -/
theorem hom_add_comm (f g : A.Hom B) : f.add g = g.add f :=
  Hom.ext _ _ fun _ x => add_comm (f.f x) (g.f x)

/-- Addition of augmented chain maps is associative. -/
theorem hom_add_assoc (f g h : A.Hom B) : (f.add g).add h = f.add (g.add h) :=
  Hom.ext _ _ fun _ x => add_assoc (f.f x) (g.f x) (h.f x)

/-- Right zero law for addition of chain maps. -/
theorem hom_add_zero (f : A.Hom B) : f.add Hom.zero = f :=
  Hom.ext _ _ fun _ x => add_zero (f.f x)

/-- Left zero law for addition of chain maps. -/
theorem hom_zero_add (f : A.Hom B) : Hom.zero.add f = f :=
  Hom.ext _ _ fun _ x => zero_add (f.f x)

/-- Subtracting a chain map from itself gives the zero chain map. -/
theorem hom_sub_self (f : A.Hom B) : f.sub f = Hom.zero :=
  Hom.ext _ _ fun _ x => sub_self (f.f x)

/-- Subtracting zero from a chain map leaves it unchanged. -/
theorem hom_sub_zero (f : A.Hom B) : f.sub Hom.zero = f :=
  Hom.ext _ _ fun _ x => sub_zero (f.f x)

/-- Composition distributes on the right over addition of chain maps. -/
theorem hom_add_compose (f₁ f₂ : A.Hom B) (g : B.Hom C) :
    (f₁.add f₂).compose g = (f₁.compose g).add (f₂.compose g) :=
  Hom.ext _ _ fun _ x => map_add g.f (f₁.f x) (f₂.f x)

/-- Composition distributes on the left over addition of chain maps. -/
theorem hom_compose_add (f : A.Hom B) (g₁ g₂ : B.Hom C) :
    f.compose (g₁.add g₂) = (f.compose g₁).add (f.compose g₂) :=
  Hom.ext _ _ fun _ _ => rfl

/-- Composition distributes on the right over subtraction of chain maps. -/
theorem hom_sub_compose (f₁ f₂ : A.Hom B) (g : B.Hom C) :
    (f₁.sub f₂).compose g = (f₁.compose g).sub (f₂.compose g) :=
  Hom.ext _ _ fun _ x => map_sub g.f (f₁.f x) (f₂.f x)

/-- Composition distributes on the left over subtraction of chain maps. -/
theorem hom_compose_sub (f : A.Hom B) (g₁ g₂ : B.Hom C) :
    f.compose (g₁.sub g₂) = (f.compose g₁).sub (f.compose g₂) :=
  Hom.ext _ _ fun _ _ => rfl

/-- Negation of an augmented chain map. -/
def homNeg (f : A.Hom B) : A.Hom B where
  f := -f.f
  comm x := by simp only [LinearMap.neg_apply, map_neg, f.comm]

/-- Scalar multiplication of an augmented chain map by a ring element. -/
def homSmul (r : k) (f : A.Hom B) : A.Hom B where
  f := r • f.f
  comm x := by simp only [LinearMap.smul_apply, map_smul, f.comm]

/-- Negating a chain map negates the induced map on homology. -/
theorem homNeg_homologyMap (f : A.Hom B) (n : ℕ) :
    (homNeg f).homologyMap n = -f.homologyMap n := by
  have h : homNeg f = Hom.zero.sub f := Hom.ext _ _ fun _ x => (zero_sub (f.f x)).symm
  rw [h, Hom.homologyMap_sub, Hom.homologyMap_zero, zero_sub]

/-- Scalar multiplication on chain maps acts by the same scalar on homology. -/
theorem homSmul_homologyMap (r : k) (f : A.Hom B) (n : ℕ) :
    (homSmul r f).homologyMap n = r • f.homologyMap n := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, hz, rfl⟩ := eq_class x
  change homologyClass (r • f.f z) _ = r • homologyClass (f.f z) (f.cycle hz)
  exact class_smul r (f.cycle hz)

/-- Scalar multiplication commutes with post-composition of chain maps. -/
theorem homSmul_compose (r : k) (f : A.Hom B) (g : B.Hom C) :
    (homSmul r f).compose g = homSmul r (f.compose g) :=
  Hom.ext _ _ fun _ x => map_smul g.f r (f.f x)

/-- Scalar multiplication commutes with pre-composition of chain maps. -/
theorem compose_homSmul (r : k) (f : A.Hom B) (g : B.Hom C) :
    f.compose (homSmul r g) = homSmul r (f.compose g) :=
  Hom.ext _ _ fun _ _ => rfl

/-- Subtraction of chain maps equals addition with the negation. -/
theorem hom_sub_eq_add_neg (f g : A.Hom B) : f.sub g = f.add (homNeg g) :=
  Hom.ext _ _ fun _ x => sub_eq_add_neg (f.f x) (g.f x)

/-- The identity morphism on an augmented complex is a quasi-isomorphism. -/
theorem hom_quasiIso_id (A : AugmentedComplex.{u, v₁} k) : (Hom.id A).QuasiIso := by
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

/-- The linear equivalence induced by the identity quasi-isomorphism is `LinearEquiv.refl`. -/
theorem hom_equiv_id (A : AugmentedComplex.{u, v₁} k) (n : ℕ) :
    (Hom.id A).equiv (hom_quasiIso_id A n) = LinearEquiv.refl k (A.H n) := by
  ext x
  change (Hom.id A).homologyMap n x = x
  rw [Hom.homologyMap_id]
  rfl

/-- A quasi-isomorphism transfers acyclicity in every degree simultaneously. -/
theorem hom_acyclic_iff {f : A.Hom B} (hf : f.QuasiIso) :
    (∀ n, A.Vanishes n) ↔ (∀ n, B.Vanishes n) :=
  ⟨fun h n => (f.vanishes_iff (hf n)).mp (h n), fun h n => (f.vanishes_iff (hf n)).mpr (h n)⟩

/-- A chain map with a two-sided homology inverse is a quasi-isomorphism. -/
theorem quasiIso_of_homology_inverse {f : A.Hom B} {g : B.Hom A}
    (hl : ∀ n, g.homologyMap n ∘ₗ f.homologyMap n = LinearMap.id)
    (hr : ∀ n, f.homologyMap n ∘ₗ g.homologyMap n = LinearMap.id) : f.QuasiIso := by
  intro n
  have hL : LeftInverse (g.homologyMap n) (f.homologyMap n) := LinearMap.congr_fun (hl n)
  have hR : RightInverse (g.homologyMap n) (f.homologyMap n) := LinearMap.congr_fun (hr n)
  exact ⟨hL.injective, hR.surjective⟩

/-- The homology class of the zero cycle is zero. -/
theorem homologyClass_zero (A : AugmentedComplex.{u, v₁} k) (n : ℕ) :
    homologyClass (0 : A.M n) Cycle.zero = 0 :=
  (class_zero Cycle.zero).mpr IsBoundary.zero

/-- Negating a cycle negates its homology class. -/
theorem homologyClass_neg {n : ℕ} {x : A.M n} (hx : A.Cycle x) :
    homologyClass (-x) ((A.Z n).neg_mem hx) = -homologyClass x hx :=
  map_neg ((A.boundary n).mkQ) ⟨x, hx⟩

end HomAlgebra

section SubcomplexLatticeAndPairs

universe u v₁ v₂ v₃

variable {k : Type u} [CommRing k]
variable {A : AugmentedComplex.{u, v₁} k} {B : AugmentedComplex.{u, v₂} k}
variable {C : AugmentedComplex.{u, v₃} k}

/-- The zero (bottom) subcomplex of an augmented complex. -/
def subcomplexBot (A : AugmentedComplex.{u, v₁} k) : A.Subcomplex where
  S := ⊥
  d_mem hx := by
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

/-- The full (top) subcomplex of an augmented complex. -/
def subcomplexTop (A : AugmentedComplex.{u, v₁} k) : A.Subcomplex where
  S := ⊤
  d_mem _ := Submodule.mem_top

/-- Every subcomplex contains the bottom subcomplex. -/
theorem bot_containedIn (T : A.Subcomplex) : ContainedIn (subcomplexBot A) T :=
  fun _ => bot_le

/-- Every subcomplex is contained in the top subcomplex. -/
theorem containedIn_top (T : A.Subcomplex) : ContainedIn T (subcomplexTop A) :=
  fun _ => le_top

/-- Reflexivity of subcomplex containment. -/
theorem containedIn_refl (T : A.Subcomplex) : ContainedIn T T :=
  fun _ => le_rfl

/-- Transitivity of subcomplex containment. -/
theorem containedIn_trans {T U V : A.Subcomplex} (h₁ : ContainedIn T U) (h₂ : ContainedIn U V) :
    ContainedIn T V :=
  fun n => (h₁ n).trans (h₂ n)

/-- Antisymmetry of subcomplex containment. -/
theorem containedIn_antisymm {T U : A.Subcomplex} (h₁ : ContainedIn T U) (h₂ : ContainedIn U T) :
    T = U :=
  Subcomplex.ext T U fun n => le_antisymm (h₁ n) (h₂ n)

/-- The bottom subcomplex is acyclic in every degree. -/
theorem subcomplexBot_vanishes (A : AugmentedComplex.{u, v₁} k) (n : ℕ) :
    (subcomplexBot A).complex.Vanishes n := by
  intro x _
  have hx : x = 0 := Subtype.ext ((Submodule.mem_bot k).mp x.property)
  rw [hx]
  exact IsBoundary.zero

/-- The inclusion of the top subcomplex is a quasi-isomorphism. -/
theorem subcomplexTop_inclusion_quasiIso (A : AugmentedComplex.{u, v₁} k) :
    (subcomplexTop A).inclusion.QuasiIso := by
  apply Hom.quasiIso_of_bijective
  intro n
  refine ⟨Subtype.val_injective, fun y => ⟨⟨y, Submodule.mem_top⟩, rfl⟩⟩

/-- The quotient by the top subcomplex is acyclic in every degree. -/
theorem subcomplexTop_quotient_vanishes (A : AugmentedComplex.{u, v₁} k) (n : ℕ) :
    (subcomplexTop A).quotientComplex.Vanishes n := by
  rw [relativeClass_vanishes]
  intro x _
  exact RelativeBoundary.away Submodule.mem_top

/-- The quotient map by the bottom subcomplex is a quasi-isomorphism. -/
theorem subcomplexBot_quotient_quasiIso (A : AugmentedComplex.{u, v₁} k) :
    (subcomplexBot A).quotientMap.QuasiIso := by
  apply Hom.quasiIso_of_bijective
  intro n
  refine ⟨?_, (subcomplexBot A).shortExact.surj n⟩
  intro x y hxy
  have hsub : x - y ∈ (subcomplexBot A).S := (subcomplexBot A).reduced_eq.mp hxy
  exact sub_eq_zero.mp ((Submodule.mem_bot k).mp hsub)

/-- Commutativity of subcomplex sum `T.plus L`. -/
theorem subcomplex_plus_comm (T L : A.Subcomplex) : T.plus L = L.plus T :=
  Subcomplex.ext _ _ fun _ => sup_comm _ _

/-- Associativity of subcomplex sum. -/
theorem subcomplex_plus_assoc (T L M : A.Subcomplex) :
    (T.plus L).plus M = T.plus (L.plus M) :=
  Subcomplex.ext _ _ fun _ => sup_assoc _ _ _

/-- Idempotence of subcomplex sum. -/
theorem subcomplex_plus_self (T : A.Subcomplex) : T.plus T = T :=
  Subcomplex.ext _ _ fun _ => sup_idem _

/-- Commutativity of subcomplex intersection `T.inter L`. -/
theorem subcomplex_inter_comm (T L : A.Subcomplex) : T.inter L = L.inter T :=
  Subcomplex.ext _ _ fun _ => inf_comm _ _

/-- Associativity of subcomplex intersection. -/
theorem subcomplex_inter_assoc (T L M : A.Subcomplex) :
    (T.inter L).inter M = T.inter (L.inter M) :=
  Subcomplex.ext _ _ fun _ => inf_assoc _ _ _

/-- Idempotence of subcomplex intersection. -/
theorem subcomplex_inter_self (T : A.Subcomplex) : T.inter T = T :=
  Subcomplex.ext _ _ fun _ => inf_idem _

/-- Universal property of `T.plus L` with respect to containment. -/
theorem subcomplex_plus_le_iff {T L M : A.Subcomplex} :
    ContainedIn (T.plus L) M ↔ ContainedIn T M ∧ ContainedIn L M := by
  constructor
  · intro h
    exact ⟨containedIn_trans (T.left_le_sum L) h, containedIn_trans (T.right_le_sum L) h⟩
  · rintro ⟨hT, hL⟩ n
    exact sup_le (hT n) (hL n)

/-- Universal property of `T.inter L` with respect to containment. -/
theorem subcomplex_le_inter_iff {T L M : A.Subcomplex} :
    ContainedIn M (T.inter L) ↔ ContainedIn M T ∧ ContainedIn M L := by
  constructor
  · intro h
    exact ⟨containedIn_trans h (T.inter_le_left L), containedIn_trans h (T.inter_le_right L)⟩
  · rintro ⟨hT, hL⟩ n
    exact le_inf (hT n) (hL n)

/-- Pullback (preimage) of a subcomplex along a chain map. -/
def subcomplexComap (f : A.Hom B) (U : B.Subcomplex) : A.Subcomplex where
  S := U.S.comap f.f
  d_mem hx := by
    change f.f (A.d _) ∈ U.S
    rw [← f.comm]
    exact U.d_mem hx

/-- Pushforward (image) of a subcomplex along a chain map. -/
def subcomplexMapImg (f : A.Hom B) (T : A.Subcomplex) : B.Subcomplex where
  S := T.S.map f.f
  d_mem hx := by
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨A.d y, T.d_mem hy, (f.comm y).symm⟩

/-- Adjunction between `subcomplexMapImg` and `subcomplexComap` expressed via `MapsInto`. -/
theorem mapsInto_iff_le_comap (f : A.Hom B) (T : A.Subcomplex) (U : B.Subcomplex) :
    MapsInto T U f ↔ ContainedIn T (subcomplexComap f U) :=
  Iff.rfl

/-- `MapsInto` holds iff the image subcomplex is contained in the target subcomplex. -/
theorem mapsInto_iff_mapImg_le (f : A.Hom B) (T : A.Subcomplex) (U : B.Subcomplex) :
    MapsInto T U f ↔ ContainedIn (subcomplexMapImg f T) U := by
  constructor
  · intro h n y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact h n hx
  · intro h n x hx
    exact h n ⟨x, hx, rfl⟩

/-- `MapsInto` is preserved under subcomplex sums. -/
theorem mapsInto_plus {f : A.Hom B} {T₁ T₂ : A.Subcomplex} {U₁ U₂ : B.Subcomplex}
    (h₁ : MapsInto T₁ U₁ f) (h₂ : MapsInto T₂ U₂ f) :
    MapsInto (T₁.plus T₂) (U₁.plus U₂) f := by
  intro n x hx
  rcases (T₁.mem_plus T₂).mp hx with ⟨a, ha, b, hb, rfl⟩
  change f.f (a + b) ∈ (U₁.plus U₂).S
  rw [map_add]
  exact (U₁.mem_plus U₂).mpr ⟨f.f a, h₁ n ha, f.f b, h₂ n hb, rfl⟩

/-- `MapsInto` is preserved under subcomplex intersections. -/
theorem mapsInto_inter {f : A.Hom B} {T₁ T₂ : A.Subcomplex} {U₁ U₂ : B.Subcomplex}
    (h₁ : MapsInto T₁ U₁ f) (h₂ : MapsInto T₂ U₂ f) :
    MapsInto (T₁.inter T₂) (U₁.inter U₂) f :=
  fun n _ ⟨hx₁, hx₂⟩ => ⟨h₁ n hx₁, h₂ n hx₂⟩

/-- Functoriality of `subcomplexMap` on homology for compositions. -/
theorem subcomplexMap_homologyMap_comp {f : A.Hom B} {g : B.Hom C}
    {T : A.Subcomplex} {U : B.Subcomplex} {V : C.Subcomplex}
    (hf : MapsInto T U f) (hg : MapsInto U V g) (n : ℕ) :
    (subcomplexMap (hf.comp hg)).homologyMap n =
      (subcomplexMap hg).homologyMap n ∘ₗ (subcomplexMap hf).homologyMap n := by
  rw [← Hom.homologyMap_comp, subcomplexMap_dec]

/-- Functoriality of `relativeMap` on homology for compositions. -/
theorem relativeMap_homologyMap_comp {f : A.Hom B} {g : B.Hom C}
    {T : A.Subcomplex} {U : B.Subcomplex} {V : C.Subcomplex}
    (hf : MapsInto T U f) (hg : MapsInto U V g) (n : ℕ) :
    (relativeMap (hf.comp hg)).homologyMap n =
      (relativeMap hg).homologyMap n ∘ₗ (relativeMap hf).homologyMap n := by
  rw [← Hom.homologyMap_comp, relativeMap_dec]

/-- `subcomplexMap` for the identity induces the identity on homology. -/
theorem subcomplexMap_homologyMap_id (T : A.Subcomplex) (h : MapsInto T T (Hom.id A)) (n : ℕ) :
    (subcomplexMap h).homologyMap n = LinearMap.id := by
  rw [subcomplexMap_ident, Hom.homologyMap_id]

/-- `relativeMap` for the identity induces the identity on homology. -/
theorem relativeMap_homologyMap_id (T : A.Subcomplex) (h : MapsInto T T (Hom.id A)) (n : ℕ) :
    (relativeMap h).homologyMap n = LinearMap.id := by
  rw [relativeMap_ident, Hom.homologyMap_id]

/-- The connecting homomorphism `H_{n+1}(A / T) → H_n(T)` of a subcomplex pair `(A, T)`. -/
def pairDelta (T : A.Subcomplex) (n : ℕ) : T.quotientComplex.H (n + 1) →ₗ[k] T.complex.H n :=
  T.shortExact.δ n

/-- Explicit formula for the pair connecting homomorphism on a relative cycle `x` with `d x ∈ T`. -/
theorem pairDelta_relativeClass (T : A.Subcomplex) {n : ℕ} {x : A.M (n + 1)}
    (hx : T.RelativeCycle x) :
    pairDelta T n (relativeClass x hx) =
      homologyClass (T.term (A.d x) ((T.relativeCycle_iff x).mp hx))
        ((T.cycle ((T.relativeCycle_iff x).mp hx)).mpr (Cycle.d x)) :=
  T.shortExact.connecting_class hx ((T.cycle _).mpr (Cycle.d x)) rfl rfl

/-- Naturality of the subcomplex pair connecting homomorphism under a pair map `(f, h)`. -/
theorem pairDelta_natural {f : A.Hom B} {T : A.Subcomplex} {U : B.Subcomplex}
    (h : MapsInto T U f) (n : ℕ) :
    pairDelta U n ∘ₗ (relativeMap h).homologyMap (n + 1) =
      (subcomplexMap h).homologyMap n ∘ₗ pairDelta T n :=
  T.shortExact.connecting_natural U.shortExact (subcomplexMap_inc h) (relativeMap_exit h)

/-- Five-lemma for pairs: if `f : A → B` and its restriction `T → U` are quasi-isomorphisms,
then the induced relative map `A / T → B / U` is a quasi-isomorphism. -/
theorem relativeMap_quasiIso_of_pair {f : A.Hom B} {T : A.Subcomplex} {U : B.Subcomplex}
    (h : MapsInto T U f) (hf : f.QuasiIso) (hT : (subcomplexMap h).QuasiIso) :
    (relativeMap h).QuasiIso :=
  T.shortExact.quasiIso_of_ladder U.shortExact (subcomplexMap_inc h) (relativeMap_exit h) hT hf

/-- If the quotient complex `A / T` is acyclic, then `T.inclusion : T → A` is a
quasi-isomorphism. -/
theorem inclusion_quasiIso_of_quotient_acyclic (T : A.Subcomplex)
    (hQ : ∀ n, T.quotientComplex.Vanishes n) : T.inclusion.QuasiIso := by
  intro n
  constructor
  · exact (injective_iff_eq_zero_of_exact T.shortExact.exact_left).mpr
      (LinearMap.ext fun x => by
        rw [vanishes_iff_zero.mp (hQ (n + 1)) x, map_zero]
        rfl)
  · exact (surjective_iff_eq_zero_of_exact T.shortExact.exact_middle).mpr
      (LinearMap.ext fun x => vanishes_iff_zero.mp (hQ n) _)

/-- Conversely, if `T.inclusion : T → A` is a quasi-isomorphism, then `A / T` is acyclic. -/
theorem quotient_acyclic_of_inclusion_quasiIso (T : A.Subcomplex)
    (hI : T.inclusion.QuasiIso) (n : ℕ) : T.quotientComplex.Vanishes n := by
  rw [vanishes_iff_zero]
  intro y
  cases n with
  | zero =>
    obtain ⟨x, rfl⟩ := T.shortExact.surjective_degree_zero y
    obtain ⟨z, rfl⟩ := (hI 0).2 x
    exact (T.shortExact.exact_middle _).mpr ⟨z, rfl⟩
  | succ m =>
    have hδ : T.shortExact.δ m y = 0 := by
      apply (hI m).1
      rw [map_zero]
      exact (T.shortExact.exact_left _).mpr ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (T.shortExact.exact_right y).mp hδ
    obtain ⟨z, rfl⟩ := (hI (m + 1)).2 x
    exact (T.shortExact.exact_middle _).mpr ⟨z, rfl⟩

/-- `T.inclusion` is a quasi-isomorphism iff the quotient complex `A / T` is acyclic. -/
theorem inclusion_quasiIso_iff_quotient_acyclic (T : A.Subcomplex) :
    T.inclusion.QuasiIso ↔ ∀ n, T.quotientComplex.Vanishes n :=
  ⟨quotient_acyclic_of_inclusion_quasiIso T, inclusion_quasiIso_of_quotient_acyclic T⟩

/-- If `T.complex` is acyclic, then `T.quotientMap : A → A / T` is a quasi-isomorphism. -/
theorem quotientMap_quasiIso_of_subcomplex_acyclic (T : A.Subcomplex)
    (hT : ∀ n, T.complex.Vanishes n) : T.quotientMap.QuasiIso := by
  intro n
  constructor
  · exact (injective_iff_eq_zero_of_exact T.shortExact.exact_middle).mpr
      (LinearMap.ext fun x => by
        rw [vanishes_iff_zero.mp (hT n) x, map_zero]
        rfl)
  · cases n with
    | zero => exact T.shortExact.surjective_degree_zero
    | succ m =>
      exact (surjective_iff_eq_zero_of_exact T.shortExact.exact_right).mpr
        (LinearMap.ext fun x => vanishes_iff_zero.mp (hT m) _)

/-- If the ambient complex `A` is acyclic, the connecting homomorphism `pairDelta T n` is
a linear equivalence `H_{n+1}(A / T) ≃ₗ[k] H_n(T)`. -/
def pairDeltaEquivOfAcyclic (T : A.Subcomplex) (hA : ∀ n, A.Vanishes n) (n : ℕ) :
    T.quotientComplex.H (n + 1) ≃ₗ[k] T.complex.H n :=
  LinearEquiv.ofBijective (pairDelta T n) (T.shortExact.bij_of_vanishes hA)

end SubcomplexLatticeAndPairs

section TripleAndFiveLemma

universe u v₁ v₂ v₃ w₁ w₂ w₃

variable {k : Type u} [CommRing k]

/-- For subcomplexes `T, L` of `A`, view `T ∩ L` as a subcomplex of `L.complex`. -/
def nestedSubcomplex {A : AugmentedComplex.{u, v₁} k} (T L : A.Subcomplex) :
    L.complex.Subcomplex where
  S := T.S.comap L.S.subtype
  d_mem hx := T.d_mem hx

/-- The canonical chain map `(nestedSubcomplex T L).quotientComplex → T.quotientComplex`
for subcomplexes `T, L` of `A`. -/
def tripleInc {A : AugmentedComplex.{u, v₁} k} (T L : A.Subcomplex) :
    (nestedSubcomplex T L).quotientComplex.Hom T.quotientComplex :=
  relativeMap (f := L.inclusion) (T := nestedSubcomplex T L) (U := T) (fun _ _ hx => hx)

/-- The canonical short exact sequence `0 → L / T → A / T → A / L → 0` of a triple `T ≤ L ≤ A`. -/
theorem triple_shortExact {A : AugmentedComplex.{u, v₁} k} {T L : A.Subcomplex}
    (p : ContainedIn T L) :
    ShortExact (tripleInc T L) (relativeInclusion p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n x y hxy
    obtain ⟨a, rfl⟩ := (nestedSubcomplex T L).exists_lift x
    obtain ⟨b, rfl⟩ := (nestedSubcomplex T L).exists_lift y
    have hdiff : a.val - b.val ∈ T.S := T.reduced_eq.mp hxy
    exact (nestedSubcomplex T L).reduced_eq.mpr hdiff
  · intro n y
    obtain ⟨a, rfl⟩ := L.exists_lift y
    exact ⟨T.quotientMap.f a, rfl⟩
  · intro n y
    obtain ⟨a, rfl⟩ := T.exists_lift y
    constructor
    · intro h
      have haL : a ∈ L.S := L.reduced_ker.mp h
      exact ⟨(nestedSubcomplex T L).quotientMap.f (L.term a haL), rfl⟩
    · rintro ⟨x, hx⟩
      obtain ⟨b, rfl⟩ := (nestedSubcomplex T L).exists_lift x
      rw [← hx]
      exact L.reduced_ker.mpr b.property

/-- Five-lemma (middle direction): in a morphism of short exact sequences, if the left and right
vertical maps are quasi-isomorphisms, then the middle vertical map is a quasi-isomorphism. -/
theorem shortExact_quasiIso_of_ladder_middle
    {A : AugmentedComplex.{u, v₁} k} {B : AugmentedComplex.{u, v₂} k}
    {C : AugmentedComplex.{u, v₃} k}
    {D : AugmentedComplex.{u, w₁} k} {E : AugmentedComplex.{u, w₂} k}
    {F : AugmentedComplex.{u, w₃} k}
    {f : A.Hom B} {g : B.Hom C} (S : ShortExact f g)
    {f' : D.Hom E} {g' : E.Hom F} (L : ShortExact f' g')
    {p : A.Hom D} {q : B.Hom E} {r : C.Hom F}
    (a : p.compose f' = f.compose q) (b : q.compose g' = g.compose r)
    (hP : p.QuasiIso) (hR : r.QuasiIso) : q.QuasiIso := by
  have hJ (n : ℕ) :
      f'.homologyMap n ∘ₗ p.homologyMap n = q.homologyMap n ∘ₗ f.homologyMap n := by
    rw [← Hom.homologyMap_comp, ← Hom.homologyMap_comp, a]
  have hK (n : ℕ) :
      g'.homologyMap n ∘ₗ q.homologyMap n = r.homologyMap n ∘ₗ g.homologyMap n := by
    rw [← Hom.homologyMap_comp, ← Hom.homologyMap_comp, b]
  have hJ_app (n : ℕ) (x : A.H n) :
      f'.homologyMap n (p.homologyMap n x) = q.homologyMap n (f.homologyMap n x) :=
    LinearMap.congr_fun (hJ n) x
  have hK_app (n : ℕ) (x : B.H n) :
      g'.homologyMap n (q.homologyMap n x) = r.homologyMap n (g.homologyMap n x) :=
    LinearMap.congr_fun (hK n) x
  have hD_app (n : ℕ) (x : C.H (n + 1)) :
      L.δ n (r.homologyMap (n + 1) x) = p.homologyMap n (S.δ n x) :=
    LinearMap.congr_fun (S.connecting_natural L a b) x
  intro n
  constructor
  · -- Injectivity of `q_*` in degree `n`
    intro x₁ x₂ hq
    suffices hker : ∀ x : B.H n, q.homologyMap n x = 0 → x = 0 by
      exact sub_eq_zero.mp (hker (x₁ - x₂) (by rw [map_sub, hq, sub_self]))
    intro x hx
    have hgx : g.homologyMap n x = 0 := by
      apply (hR n).1
      rw [map_zero, ← hK_app n x, hx, map_zero]
    obtain ⟨u, rfl⟩ := (S.exact_middle x).mp hgx
    have hfpu : f'.homologyMap n (p.homologyMap n u) = 0 := by
      rw [hJ_app n u, hx]
    obtain ⟨w', hw'⟩ := (L.exact_left (p.homologyMap n u)).mp hfpu
    obtain ⟨w, rfl⟩ := (hR (n + 1)).2 w'
    have hp_eq : p.homologyMap n (S.δ n w) = p.homologyMap n u := by
      rw [← hD_app n w, hw']
    have hu : S.δ n w = u := (hP n).1 hp_eq
    rw [← hu]
    exact (S.exact_left _).mpr ⟨w, rfl⟩
  · -- Surjectivity of `q_*` in degree `n`
    intro y
    obtain ⟨z, hz⟩ := (hR n).2 (g'.homologyMap n y)
    have hLift : ∃ x : B.H n, g.homologyMap n x = z := by
      cases n with
      | zero => exact S.surjective_degree_zero z
      | succ m =>
        have hδz : S.δ m z = 0 := by
          apply (hP m).1
          rw [map_zero, ← hD_app m z, hz]
          exact (L.exact_right _).mpr ⟨y, rfl⟩
        exact (S.exact_right z).mp hδz
    obtain ⟨x, hx⟩ := hLift
    have hgdiff : g'.homologyMap n (y - q.homologyMap n x) = 0 := by
      rw [map_sub, hK_app n x, hx, hz, sub_self]
    obtain ⟨v', hv'⟩ := (L.exact_middle _).mp hgdiff
    obtain ⟨v, rfl⟩ := (hP n).2 v'
    refine ⟨x + f.homologyMap n v, ?_⟩
    rw [map_add, ← hJ_app n v, hv', add_sub_cancel]

/-- Five-lemma (left direction): in a morphism of short exact sequences, if the middle and right
vertical maps are quasi-isomorphisms, then the left vertical map is a quasi-isomorphism. -/
theorem shortExact_quasiIso_of_ladder_left
    {A : AugmentedComplex.{u, v₁} k} {B : AugmentedComplex.{u, v₂} k}
    {C : AugmentedComplex.{u, v₃} k}
    {D : AugmentedComplex.{u, w₁} k} {E : AugmentedComplex.{u, w₂} k}
    {F : AugmentedComplex.{u, w₃} k}
    {f : A.Hom B} {g : B.Hom C} (S : ShortExact f g)
    {f' : D.Hom E} {g' : E.Hom F} (L : ShortExact f' g')
    {p : A.Hom D} {q : B.Hom E} {r : C.Hom F}
    (a : p.compose f' = f.compose q) (b : q.compose g' = g.compose r)
    (hQ : q.QuasiIso) (hR : r.QuasiIso) : p.QuasiIso := by
  have hJ (n : ℕ) :
      f'.homologyMap n ∘ₗ p.homologyMap n = q.homologyMap n ∘ₗ f.homologyMap n := by
    rw [← Hom.homologyMap_comp, ← Hom.homologyMap_comp, a]
  have hK (n : ℕ) :
      g'.homologyMap n ∘ₗ q.homologyMap n = r.homologyMap n ∘ₗ g.homologyMap n := by
    rw [← Hom.homologyMap_comp, ← Hom.homologyMap_comp, b]
  have hJ_app (n : ℕ) (x : A.H n) :
      f'.homologyMap n (p.homologyMap n x) = q.homologyMap n (f.homologyMap n x) :=
    LinearMap.congr_fun (hJ n) x
  have hK_app (n : ℕ) (x : B.H n) :
      g'.homologyMap n (q.homologyMap n x) = r.homologyMap n (g.homologyMap n x) :=
    LinearMap.congr_fun (hK n) x
  have hD_app (n : ℕ) (x : C.H (n + 1)) :
      L.δ n (r.homologyMap (n + 1) x) = p.homologyMap n (S.δ n x) :=
    LinearMap.congr_fun (S.connecting_natural L a b) x
  intro n
  constructor
  · intro x₁ x₂ hp
    suffices hker : ∀ x : A.H n, p.homologyMap n x = 0 → x = 0 by
      exact sub_eq_zero.mp (hker (x₁ - x₂) (by rw [map_sub, hp, sub_self]))
    intro x hx
    have hfx : f.homologyMap n x = 0 := by
      apply (hQ n).1
      rw [map_zero, ← hJ_app n x, hx, map_zero]
    obtain ⟨z, rfl⟩ := (S.exact_left x).mp hfx
    have hLrz : L.δ n (r.homologyMap (n + 1) z) = 0 := by
      rw [hD_app n z, hx]
    obtain ⟨y', hy'⟩ := (L.exact_right _).mp hLrz
    obtain ⟨y, rfl⟩ := (hQ (n + 1)).2 y'
    have hgy : g.homologyMap (n + 1) y = z := by
      apply (hR (n + 1)).1
      rw [← hK_app (n + 1) y, hy']
    rw [← hgy]
    exact (S.exact_right _).mpr ⟨y, rfl⟩
  · intro u'
    obtain ⟨y, hy⟩ := (hQ n).2 (f'.homologyMap n u')
    have hgy : g.homologyMap n y = 0 := by
      apply (hR n).1
      rw [map_zero, ← hK_app n y, hy]
      exact (L.exact_middle _).mpr ⟨u', rfl⟩
    obtain ⟨x, hx⟩ := (S.exact_middle y).mp hgy
    have hfdiff : f'.homologyMap n (u' - p.homologyMap n x) = 0 := by
      rw [map_sub, hJ_app n x, hx, hy, sub_self]
    obtain ⟨w', hw'⟩ := (L.exact_left _).mp hfdiff
    obtain ⟨w, rfl⟩ := (hR (n + 1)).2 w'
    refine ⟨x + S.δ n w, ?_⟩
    rw [map_add, ← hD_app n w, hw', add_sub_cancel]

/-- Vanishing in a short exact sequence propagates from the ends to the middle. -/
theorem shortExact_vanishes_middle
    {A : AugmentedComplex.{u, v₁} k} {B : AugmentedComplex.{u, v₂} k}
    {C : AugmentedComplex.{u, v₃} k}
    {f : A.Hom B} {g : B.Hom C} (S : ShortExact f g) {n : ℕ}
    (hA : A.Vanishes n) (hC : C.Vanishes n) : B.Vanishes n := by
  rw [vanishes_iff_zero]
  intro y
  obtain ⟨x, rfl⟩ := (S.exact_middle y).mp (vanishes_iff_zero.mp hC _)
  rw [vanishes_iff_zero.mp hA x, map_zero]

/-- Vanishing in a short exact sequence propagates from the middle and right to the left. -/
theorem shortExact_vanishes_left
    {A : AugmentedComplex.{u, v₁} k} {B : AugmentedComplex.{u, v₂} k}
    {C : AugmentedComplex.{u, v₃} k}
    {f : A.Hom B} {g : B.Hom C} (S : ShortExact f g) {n : ℕ}
    (hB : B.Vanishes n) (hC : C.Vanishes (n + 1)) : A.Vanishes n := by
  rw [vanishes_iff_zero]
  intro x
  obtain ⟨z, rfl⟩ := (S.exact_left x).mp (vanishes_iff_zero.mp hB _)
  rw [vanishes_iff_zero.mp hC z, map_zero]

/-- Vanishing in a short exact sequence propagates from the left and middle to the right. -/
theorem shortExact_vanishes_right
    {A : AugmentedComplex.{u, v₁} k} {B : AugmentedComplex.{u, v₂} k}
    {C : AugmentedComplex.{u, v₃} k}
    {f : A.Hom B} {g : B.Hom C} (S : ShortExact f g) {n : ℕ}
    (hA : ∀ m, m + 1 = n → A.Vanishes m) (hB : B.Vanishes n) : C.Vanishes n := by
  rw [vanishes_iff_zero]
  intro z
  cases n with
  | zero =>
    obtain ⟨y, rfl⟩ := S.surjective_degree_zero z
    rw [vanishes_iff_zero.mp hB y, map_zero]
  | succ m =>
    obtain ⟨y, rfl⟩ := (S.exact_right z).mp (vanishes_iff_zero.mp (hA m rfl) _)
    rw [vanishes_iff_zero.mp hB y, map_zero]

end TripleAndFiveLemma

section DirectSumAndMayerVietoris

universe u v₁ v₂ v₃ v₄

variable {k : Type u} [CommRing k]
variable {A : AugmentedComplex.{u, v₁} k} {B : AugmentedComplex.{u, v₂} k}
variable {C : AugmentedComplex.{u, v₃} k} {D : AugmentedComplex.{u, v₄} k}

/-- The canonical split short exact sequence `0 → A → A ⊕ B → B → 0`. -/
theorem directSum_shortExact (A : AugmentedComplex.{u, v₁} k) (B : AugmentedComplex.{u, v₂} k) :
    ShortExact (directSum.i₁ A B) (directSum.π₂ A B) := by
  refine ⟨fun _ => LinearMap.inl_injective, fun _ => LinearMap.snd_surjective, fun _ x => ?_⟩
  constructor
  · intro hx
    exact ⟨x.1, Prod.ext rfl hx.symm⟩
  · rintro ⟨a, rfl⟩
    rfl

/-- The swapped split short exact sequence `0 → B → A ⊕ B → A → 0`. -/
theorem directSum_shortExact_swap (A : AugmentedComplex.{u, v₁} k)
    (B : AugmentedComplex.{u, v₂} k) :
    ShortExact (directSum.i₂ A B) (directSum.π₁ A B) := by
  refine ⟨fun _ => LinearMap.inr_injective, fun _ => LinearMap.fst_surjective, fun _ x => ?_⟩
  constructor
  · intro hx
    exact ⟨x.2, Prod.ext hx.symm rfl⟩
  · rintro ⟨b, rfl⟩
    rfl

/-- The connecting homomorphism of the split direct-sum short exact sequence vanishes. -/
theorem directSum_connecting_eq_zero (A : AugmentedComplex.{u, v₁} k)
    (B : AugmentedComplex.{u, v₂} k) (n : ℕ) :
    (directSum_shortExact A B).δ n = 0 := by
  apply LinearMap.ext
  intro z
  have hsurj : Surjective ((directSum.π₂ A B).homologyMap (n + 1)) := by
    intro w
    refine ⟨(directSum.i₂ A B).homologyMap (n + 1) w, ?_⟩
    rw [← LinearMap.comp_apply, ← Hom.homologyMap_comp, directSum.snd_inr, Hom.homologyMap_id]
    rfl
  obtain ⟨y, rfl⟩ := hsurj z
  exact ((directSum_shortExact A B).exact_right _).mpr ⟨y, rfl⟩

/-- The symmetry isomorphism `A ⊕ B → B ⊕ A` on direct sums of augmented complexes. -/
def directSumSwap (A : AugmentedComplex.{u, v₁} k) (B : AugmentedComplex.{u, v₂} k) :
    (A.directSum B).Hom (B.directSum A) :=
  directSum.mk (directSum.π₂ A B) (directSum.π₁ A B)

/-- `directSumSwap` is an involution. -/
theorem directSumSwap_comp_swap (A : AugmentedComplex.{u, v₁} k)
    (B : AugmentedComplex.{u, v₂} k) :
    (directSumSwap A B).compose (directSumSwap B A) = Hom.id (A.directSum B) :=
  Hom.ext _ _ fun _ _ => Prod.ext rfl rfl

/-- `directSumSwap` is a quasi-isomorphism. -/
theorem directSumSwap_quasiIso (A : AugmentedComplex.{u, v₁} k)
    (B : AugmentedComplex.{u, v₂} k) : (directSumSwap A B).QuasiIso := by
  apply Hom.quasiIso_of_bijective
  intro n
  refine ⟨fun x y h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
    fun y => ⟨(y.2, y.1), Prod.ext rfl rfl⟩⟩

/-- Functorial direct sum of two chain maps `f : A → C` and `g : B → D`. -/
def directSumMap (f : A.Hom C) (g : B.Hom D) : (A.directSum B).Hom (C.directSum D) :=
  directSum.mk ((directSum.π₁ A B).compose f) ((directSum.π₂ A B).compose g)

/-- Functoriality of `directSumMap` on identities. -/
theorem directSumMap_id (A : AugmentedComplex.{u, v₁} k) (B : AugmentedComplex.{u, v₂} k) :
    directSumMap (Hom.id A) (Hom.id B) = Hom.id (A.directSum B) :=
  Hom.ext _ _ fun _ _ => Prod.ext rfl rfl

/-- Functoriality of `directSumMap` on compositions. -/
theorem directSumMap_comp {E : AugmentedComplex.{u, v₁} k} {F : AugmentedComplex.{u, v₂} k}
    (f₁ : A.Hom C) (f₂ : C.Hom E) (g₁ : B.Hom D) (g₂ : D.Hom F) :
    (directSumMap f₁ g₁).compose (directSumMap f₂ g₂) =
      directSumMap (f₁.compose f₂) (g₁.compose g₂) :=
  Hom.ext _ _ fun _ _ => Prod.ext rfl rfl

/-- Naturality of `directSum.homologyEquiv` with respect to `directSumMap`. -/
theorem directSumMap_homologyEquiv (f : A.Hom C) (g : B.Hom D) (n : ℕ)
    (x : (A.directSum B).H n) :
    directSum.homologyEquiv C D n ((directSumMap f g).homologyMap n x) =
      (f.homologyMap n (directSum.homologyEquiv A B n x).1,
       g.homologyMap n (directSum.homologyEquiv A B n x).2) := by
  apply Prod.ext
  · change (directSum.π₁ C D).homologyMap n ((directSumMap f g).homologyMap n x) =
      f.homologyMap n ((directSum.π₁ A B).homologyMap n x)
    rw [← LinearMap.comp_apply, ← Hom.homologyMap_comp, ← LinearMap.comp_apply,
      ← Hom.homologyMap_comp]
    have h : (directSumMap f g).compose (directSum.π₁ C D) = (directSum.π₁ A B).compose f :=
      Hom.ext _ _ fun _ _ => rfl
    rw [h]
  · change (directSum.π₂ C D).homologyMap n ((directSumMap f g).homologyMap n x) =
      g.homologyMap n ((directSum.π₂ A B).homologyMap n x)
    rw [← LinearMap.comp_apply, ← Hom.homologyMap_comp, ← LinearMap.comp_apply,
      ← Hom.homologyMap_comp]
    have h : (directSumMap f g).compose (directSum.π₂ C D) = (directSum.π₂ A B).compose g :=
      Hom.ext _ _ fun _ _ => rfl
    rw [h]

/-- The direct sum of two quasi-isomorphisms is a quasi-isomorphism. -/
theorem directSumMap_quasiIso {f : A.Hom C} {g : B.Hom D}
    (hf : f.QuasiIso) (hg : g.QuasiIso) : (directSumMap f g).QuasiIso := by
  intro n
  have hcomp :
      (directSum.homologyEquiv C D n).toLinearMap ∘ₗ (directSumMap f g).homologyMap n =
        (LinearMap.prodMap (f.homologyMap n) (g.homologyMap n)) ∘ₗ
          (directSum.homologyEquiv A B n).toLinearMap := by
    apply LinearMap.ext
    intro x
    exact directSumMap_homologyEquiv f g n x
  have hprod : Bijective (LinearMap.prodMap (f.homologyMap n) (g.homologyMap n)) :=
    ⟨(hf n).1.prodMap (hg n).1, (hf n).2.prodMap (hg n).2⟩
  have hrhs : Bijective ((directSum.homologyEquiv C D n).toLinearMap ∘ₗ
      (directSumMap f g).homologyMap n) := by
    rw [hcomp]
    exact hprod.comp (directSum.homologyEquiv A B n).bijective
  refine ⟨fun x y hxy => hrhs.1 (by simp [hxy]), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hrhs.2 (directSum.homologyEquiv C D n y)
  exact ⟨x, (directSum.homologyEquiv C D n).injective hx⟩

/-- A direct sum vanishes in degree `n` iff both summands vanish in degree `n`. -/
theorem directSum_vanishes_iff (A : AugmentedComplex.{u, v₁} k) (B : AugmentedComplex.{u, v₂} k)
    (n : ℕ) : (A.directSum B).Vanishes n ↔ A.Vanishes n ∧ B.Vanishes n := by
  constructor
  · intro h
    have : Subsingleton ((A.directSum B).H n) := vanishes_iff.mp h
    have : Subsingleton (A.H n × B.H n) := (directSum.homologyEquiv A B n).surjective.subsingleton
    refine ⟨vanishes_iff.mpr (LinearMap.inl_injective (R := k) (M := A.H n)
        (M₂ := B.H n)).subsingleton,
      vanishes_iff.mpr (LinearMap.inr_injective (R := k) (M := A.H n)
        (M₂ := B.H n)).subsingleton⟩
  · rintro ⟨hA, hB⟩
    exact vanishes_directSum hA hB

/-- The Mayer–Vietoris connecting homomorphism `H_{n+1}(T + L) → H_n(T ∩ L)` for two
subcomplexes `T, L` of `A`. -/
def mayerVietorisDelta (T L : A.Subcomplex) (n : ℕ) :
    (T.plus L).complex.H (n + 1) →ₗ[k] (T.inter L).complex.H n :=
  (T.unionSeq L).δ n

/-- Naturality of the Mayer–Vietoris short exact sequence under a chain map `f : A → B`
preserving two subcomplexes. -/
theorem mayerVietoris_natural {f : A.Hom B} {T₁ T₂ : A.Subcomplex} {U₁ U₂ : B.Subcomplex}
    (h₁ : MapsInto T₁ U₁ f) (h₂ : MapsInto T₂ U₂ f) (n : ℕ) :
    mayerVietorisDelta U₁ U₂ n ∘ₗ (subcomplexMap (mapsInto_plus h₁ h₂)).homologyMap (n + 1) =
      (subcomplexMap (mapsInto_inter h₁ h₂)).homologyMap n ∘ₗ mayerVietorisDelta T₁ T₂ n := by
  apply (T₁.unionSeq T₂).connecting_natural (U₁.unionSeq U₂)
    (q := directSumMap (subcomplexMap h₁) (subcomplexMap h₂))
  · apply Hom.ext
    intro _ _
    exact Prod.ext rfl rfl
  · apply Hom.ext
    intro _ x
    apply Subtype.ext
    change f.f x.1.val + (0 - f.f x.2.val) = f.f (x.1.val + (0 - x.2.val))
    rw [map_add, map_sub, map_zero]

/-- If both `T.complex` and `L.complex` are acyclic, then the Mayer–Vietoris connecting
homomorphism gives a linear equivalence `H_{n+1}(T + L) ≃ₗ[k] H_n(T ∩ L)`. -/
def mayerVietorisDeltaEquivOfAcyclic (T L : A.Subcomplex)
    (hT : ∀ n, T.complex.Vanishes n) (hL : ∀ n, L.complex.Vanishes n) (n : ℕ) :
    (T.plus L).complex.H (n + 1) ≃ₗ[k] (T.inter L).complex.H n :=
  LinearEquiv.ofBijective (mayerVietorisDelta T L n)
    ((T.unionSeq L).bij_of_vanishes fun m => vanishes_directSum (hT m) (hL m))

/-- If the intersection `T ∩ L` is acyclic, then `T.fromUnion L : T ⊕ L → T + L` is a
quasi-isomorphism. -/
theorem mayerVietoris_fromUnion_quasiIso_of_inter_acyclic (T L : A.Subcomplex)
    (hI : ∀ n, (T.inter L).complex.Vanishes n) : (T.fromUnion L).QuasiIso := by
  intro n
  constructor
  · exact (injective_iff_eq_zero_of_exact (T.unionSeq L).exact_middle).mpr
      (LinearMap.ext fun x => by
        rw [vanishes_iff_zero.mp (hI n) x, map_zero]
        rfl)
  · cases n with
    | zero => exact (T.unionSeq L).surjective_degree_zero
    | succ m =>
      exact (surjective_iff_eq_zero_of_exact (T.unionSeq L).exact_right).mpr
        (LinearMap.ext fun x => vanishes_iff_zero.mp (hI m) _)

/-- **Algebraic Excision (Second Isomorphism Theorem for Subcomplexes)**:
the canonical chain map `T / (T ∩ L) → (T + L) / L` induced by `T → T + L`. -/
def subcomplexExcisionMap (T L : A.Subcomplex) :
    (nestedSubcomplex (T.inter L) T).quotientComplex.Hom
      (nestedSubcomplex L (T.plus L)).quotientComplex :=
  relativeMap (f := inclusionMap (T.left_le_sum L))
    (T := nestedSubcomplex (T.inter L) T)
    (U := nestedSubcomplex L (T.plus L))
    (fun _ _ hx => hx.2)

/-- The algebraic excision map `T / (T ∩ L) → (T + L) / L` is bijective in every degree, hence a
quasi-isomorphism. -/
theorem subcomplexExcisionMap_quasiIso (T L : A.Subcomplex) :
    (subcomplexExcisionMap T L).QuasiIso := by
  apply Hom.quasiIso_of_bijective
  intro n
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := (nestedSubcomplex (T.inter L) T).exists_lift x
    obtain ⟨b, rfl⟩ := (nestedSubcomplex (T.inter L) T).exists_lift y
    have hdiffL : a.val - b.val ∈ L.S := (nestedSubcomplex L (T.plus L)).reduced_eq.mp hxy
    have hdiffT : a.val - b.val ∈ T.S := T.S.sub_mem a.property b.property
    exact (nestedSubcomplex (T.inter L) T).reduced_eq.mpr ⟨hdiffT, hdiffL⟩
  · intro y
    obtain ⟨z, rfl⟩ := (nestedSubcomplex L (T.plus L)).exists_lift y
    rcases (T.mem_plus L).mp z.property with ⟨a, ha, b, hb, hab⟩
    refine ⟨(nestedSubcomplex (T.inter L) T).quotientMap.f (T.term a ha), ?_⟩
    apply (nestedSubcomplex L (T.plus L)).reduced_eq.mpr
    change a - z.val ∈ L.S
    have hsub : a - z.val = -b := by rw [← hab]; abel
    rw [hsub]
    exact L.S.neg_mem hb

/-- Linear equivalence on homology induced by algebraic subcomplex excision:
`H_n(T / (T ∩ L)) ≃ₗ[k] H_n((T + L) / L)`. -/
def subcomplexExcisionEquiv (T L : A.Subcomplex) (n : ℕ) :
    (nestedSubcomplex (T.inter L) T).quotientComplex.H n ≃ₗ[k]
      (nestedSubcomplex L (T.plus L)).quotientComplex.H n :=
  (subcomplexExcisionMap T L).equiv (subcomplexExcisionMap_quasiIso T L n)

end DirectSumAndMayerVietoris

/-- **Section 1 Bundled Package**: collects the subcomplex pair exact sequence, triple exact
sequence, direct-sum splitting, Mayer–Vietoris exactness, and algebraic subcomplex excision for
two subcomplexes `T, L` of an augmented complex `A`. -/
structure AugmentedComplexExactDirectSumPackage {k : Type*} [CommRing k]
    {A : AugmentedComplex k} (T L : A.Subcomplex) : Prop where
  /-- Pair short exact sequence for `T`. -/
  pair_shortExact_left : ShortExact T.inclusion T.quotientMap
  /-- Pair short exact sequence for `L`. -/
  pair_shortExact_right : ShortExact L.inclusion L.quotientMap
  /-- Triple short exact sequence `0 → T / (T ∩ L) → A / (T ∩ L) → A / T → 0`. -/
  triple_shortExact_left : ShortExact (tripleInc (T.inter L) T)
    (relativeInclusion (T.inter_le_left L))
  /-- Split short exact sequence `0 → T → T ⊕ L → L → 0`. -/
  directSum_split : ShortExact (directSum.i₁ T.complex L.complex)
    (directSum.π₂ T.complex L.complex)
  /-- Mayer–Vietoris short exact sequence `0 → T ∩ L → T ⊕ L → T + L → 0`. -/
  mayerVietoris_seq : ShortExact (T.diagonal L) (T.fromUnion L)
  /-- Algebraic excision quasi-isomorphism `T / (T ∩ L) ≃ (T + L) / L`. -/
  excision_quasiIso : (subcomplexExcisionMap T L).QuasiIso

/-- Every pair of subcomplexes `T, L` of an augmented complex `A` satisfies
`AugmentedComplexExactDirectSumPackage T L`. -/
theorem augmentedComplexExactDirectSumPackage_mk {k : Type*} [CommRing k]
    {A : AugmentedComplex k} (T L : A.Subcomplex) :
    AugmentedComplexExactDirectSumPackage T L where
  pair_shortExact_left := T.shortExact
  pair_shortExact_right := L.shortExact
  triple_shortExact_left := triple_shortExact (T.inter_le_left L)
  directSum_split := directSum_shortExact T.complex L.complex
  mayerVietoris_seq := T.unionSeq L
  excision_quasiIso := subcomplexExcisionMap_quasiIso T L

end BasicsSubcomplexExactDirectSum

/-!
## Section 2: Chain Homotopy, Small-Chain Quasi-Isomorphisms, Euler Characteristic & Concentration
-/

section HomotopySmallChainsEulerConcentration

section ChainHomotopyCalculus

universe u v₁ v₂ v₃ v₄

variable {k : Type u} [CommRing k]
variable {A : AugmentedComplex.{u, v₁} k} {B : AugmentedComplex.{u, v₂} k}
variable {C : AugmentedComplex.{u, v₃} k} {D : AugmentedComplex.{u, v₄} k}

/-- Reflexivity of chain homotopy. -/
def chainHomotopyRefl (f : A.Hom B) : ChainHomotopy f f where
  l := 0
  homotopy_zero x := by simp
  homotopy_succ x := by simp

/-- Symmetry of chain homotopy. -/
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

/-- Addition of chain homotopies. -/
def chainHomotopyAdd {f₁ g₁ f₂ g₂ : A.Hom B}
    (H₁ : ChainHomotopy f₁ g₁) (H₂ : ChainHomotopy f₂ g₂) :
    ChainHomotopy (f₁.add f₂) (g₁.add g₂) where
  l := H₁.l + H₂.l
  homotopy_zero x := by
    change (f₁.f x + f₂.f x) - (g₁.f x + g₂.f x) = B.d (H₁.l x + H₂.l x)
    rw [map_add, ← H₁.homotopy_zero x, ← H₂.homotopy_zero x]
    abel
  homotopy_succ x := by
    change (f₁.f x + f₂.f x) - (g₁.f x + g₂.f x) =
      B.d (H₁.l x + H₂.l x) + (H₁.l (A.d x) + H₂.l (A.d x))
    rw [map_add]
    have h1 := H₁.homotopy_succ x
    have h2 := H₂.homotopy_succ x
    calc
      (f₁.f x + f₂.f x) - (g₁.f x + g₂.f x)
          = (f₁.f x - g₁.f x) + (f₂.f x - g₂.f x) := by abel
      _ = (B.d (H₁.l x) + H₁.l (A.d x)) + (B.d (H₂.l x) + H₂.l (A.d x)) := by rw [h1, h2]
      _ = (B.d (H₁.l x) + B.d (H₂.l x)) + (H₁.l (A.d x) + H₂.l (A.d x)) := by abel

/-- Scalar multiplication of a chain homotopy. -/
def chainHomotopySmul (r : k) {f g : A.Hom B} (H : ChainHomotopy f g) :
    ChainHomotopy (homSmul r f) (homSmul r g) where
  l := r • H.l
  homotopy_zero x := by
    change r • f.f x - r • g.f x = B.d (r • H.l x)
    rw [← smul_sub, H.homotopy_zero x, map_smul]
  homotopy_succ x := by
    change r • f.f x - r • g.f x = B.d (r • H.l x) + r • H.l (A.d x)
    rw [← smul_sub, H.homotopy_succ x, smul_add, map_smul]

/-- Direct sum of two chain homotopies. -/
def chainHomotopyDirectSum {f₁ g₁ : A.Hom C} {f₂ g₂ : B.Hom D}
    (H₁ : ChainHomotopy f₁ g₁) (H₂ : ChainHomotopy f₂ g₂) :
    ChainHomotopy (directSumMap f₁ f₂) (directSumMap g₁ g₂) where
  l := LinearMap.prodMap H₁.l H₂.l
  homotopy_zero x := Prod.ext (H₁.homotopy_zero x.1) (H₂.homotopy_zero x.2)
  homotopy_succ x := Prod.ext (H₁.homotopy_succ x.1) (H₂.homotopy_succ x.2)

/-- A chain homotopy preserving subcomplexes induces equal maps on subcomplex homology. -/
theorem chainHomotopy_restrict_homologous {f g : A.Hom B} (H : ChainHomotopy f g)
    {T : A.Subcomplex} {U : B.Subcomplex}
    (hF : T.MapsInto U f) (hG : T.MapsInto U g) (hP : H.PreservesSubcomplex T U) (n : ℕ) :
    (subcomplexMap hF).homologyMap n = (subcomplexMap hG).homologyMap n :=
  (H.restrictHomotopy hF hG hP).homologous

/-- A chain homotopy preserving subcomplexes induces equal maps on relative quotient homology. -/
theorem chainHomotopy_quotient_homologous {f g : A.Hom B} (H : ChainHomotopy f g)
    {T : A.Subcomplex} {U : B.Subcomplex}
    (hF : T.MapsInto U f) (hG : T.MapsInto U g) (hP : H.PreservesSubcomplex T U) (n : ℕ) :
    (relativeMap hF).homologyMap n = (relativeMap hG).homologyMap n :=
  (H.quotientHomotopy hF hG hP).homologous

/-- `PreservesSubcomplex` is closed under transitivity of chain homotopies. -/
theorem preservesSubcomplex_trans {f g h : A.Hom B}
    {H₁ : ChainHomotopy f g} {H₂ : ChainHomotopy g h}
    {T : A.Subcomplex} {U : B.Subcomplex}
    (p₁ : H₁.PreservesSubcomplex T U) (p₂ : H₂.PreservesSubcomplex T U) :
    (H₁.trans H₂).PreservesSubcomplex T U :=
  fun n _ hx => U.S.add_mem (p₁ n hx) (p₂ n hx)

/-- `PreservesSubcomplex` is closed under subcomplex intersections. -/
theorem preservesSubcomplex_inter {f g : A.Hom B} {H : ChainHomotopy f g}
    {T₁ T₂ : A.Subcomplex} {U₁ U₂ : B.Subcomplex}
    (p₁ : H.PreservesSubcomplex T₁ U₁) (p₂ : H.PreservesSubcomplex T₂ U₂) :
    H.PreservesSubcomplex (T₁.inter T₂) (U₁.inter U₂) :=
  fun n _ ⟨hx₁, hx₂⟩ => ⟨p₁ n hx₁, p₂ n hx₂⟩

/-- `PreservesSubcomplex` is closed under subcomplex sums. -/
theorem preservesSubcomplex_plus {f g : A.Hom B} {H : ChainHomotopy f g}
    {T₁ T₂ : A.Subcomplex} {U₁ U₂ : B.Subcomplex}
    (p₁ : H.PreservesSubcomplex T₁ U₁) (p₂ : H.PreservesSubcomplex T₂ U₂) :
    H.PreservesSubcomplex (T₁.plus T₂) (U₁.plus U₂) := by
  intro n x hx
  rcases (T₁.mem_plus T₂).mp hx with ⟨a, ha, b, hb, rfl⟩
  change H.l (a + b) ∈ (U₁.plus U₂).S
  rw [map_add]
  exact (U₁.mem_plus U₂).mpr ⟨H.l a, p₁ n ha, H.l b, p₂ n hb, rfl⟩

/-- A chain homotopy equivalence between two augmented complexes. -/
structure ChainHomotopyEquiv (A : AugmentedComplex.{u, v₁} k) (B : AugmentedComplex.{u, v₂} k) where
  /-- Forward chain map. -/
  toFun : A.Hom B
  /-- Inverse chain map. -/
  invFun : B.Hom A
  /-- Chain homotopy `invFun ∘ toFun ≃ id_A`. -/
  leftInv : ChainHomotopy (toFun.compose invFun) (Hom.id A)
  /-- Chain homotopy `toFun ∘ invFun ≃ id_B`. -/
  rightInv : ChainHomotopy (invFun.compose toFun) (Hom.id B)

/-- Reflexivity of `ChainHomotopyEquiv`. -/
def ChainHomotopyEquiv.refl (A : AugmentedComplex.{u, v₁} k) : ChainHomotopyEquiv A A where
  toFun := Hom.id A
  invFun := Hom.id A
  leftInv := chainHomotopyRefl (Hom.id A)
  rightInv := chainHomotopyRefl (Hom.id A)

/-- Symmetry of `ChainHomotopyEquiv`. -/
def ChainHomotopyEquiv.symm (e : ChainHomotopyEquiv A B) : ChainHomotopyEquiv B A where
  toFun := e.invFun
  invFun := e.toFun
  leftInv := e.rightInv
  rightInv := e.leftInv

/-- Transitivity of `ChainHomotopyEquiv`. -/
def ChainHomotopyEquiv.trans (e₁ : ChainHomotopyEquiv A B) (e₂ : ChainHomotopyEquiv B C) :
    ChainHomotopyEquiv A C where
  toFun := e₁.toFun.compose e₂.toFun
  invFun := e₂.invFun.compose e₁.invFun
  leftInv := by
    have h₁ : ((e₁.toFun.compose e₂.toFun).compose (e₂.invFun.compose e₁.invFun)) =
        e₁.toFun.compose ((e₂.toFun.compose e₂.invFun).compose e₁.invFun) :=
      Hom.ext _ _ fun _ _ => rfl
    have h₂ : e₁.toFun.compose ((Hom.id B).compose e₁.invFun) = e₁.toFun.compose e₁.invFun :=
      Hom.ext _ _ fun _ _ => rfl
    rw [h₁]
    exact ((chainHomotopyPost e₂.leftInv e₁.invFun).pre e₁.toFun).trans
      (h₂.symm ▸ e₁.leftInv)
  rightInv := by
    have h₁ : ((e₂.invFun.compose e₁.invFun).compose (e₁.toFun.compose e₂.toFun)) =
        e₂.invFun.compose ((e₁.invFun.compose e₁.toFun).compose e₂.toFun) :=
      Hom.ext _ _ fun _ _ => rfl
    have h₂ : e₂.invFun.compose ((Hom.id B).compose e₂.toFun) = e₂.invFun.compose e₂.toFun :=
      Hom.ext _ _ fun _ _ => rfl
    rw [h₁]
    exact ((chainHomotopyPost e₁.rightInv e₂.toFun).pre e₂.invFun).trans
      (h₂.symm ▸ e₂.rightInv)

/-- The forward map of a `ChainHomotopyEquiv` is a quasi-isomorphism. -/
theorem ChainHomotopyEquiv.quasiIso_toFun (e : ChainHomotopyEquiv A B) : e.toFun.QuasiIso := by
  apply quasiIso_of_homology_inverse (g := e.invFun)
  · intro n
    rw [← Hom.homologyMap_comp, e.leftInv.homologous, Hom.homologyMap_id]
  · intro n
    rw [← Hom.homologyMap_comp, e.rightInv.homologous, Hom.homologyMap_id]

/-- The inverse map of a `ChainHomotopyEquiv` is a quasi-isomorphism. -/
theorem ChainHomotopyEquiv.quasiIso_invFun (e : ChainHomotopyEquiv A B) : e.invFun.QuasiIso :=
  e.symm.quasiIso_toFun

/-- The linear equivalence on homology induced by a `ChainHomotopyEquiv`. -/
def ChainHomotopyEquiv.homologyEquiv (e : ChainHomotopyEquiv A B) (n : ℕ) :
    A.H n ≃ₗ[k] B.H n :=
  e.toFun.equiv (e.quasiIso_toFun n)

/-- A chain homotopy equivalence preserves vanishing in every degree. -/
theorem ChainHomotopyEquiv.vanishes_iff (e : ChainHomotopyEquiv A B) (n : ℕ) :
    A.Vanishes n ↔ B.Vanishes n :=
  e.toFun.vanishes_iff (e.quasiIso_toFun n)

/-- A chain-contractible complex (one with a contracting homotopy `id ≃ 0`) is acyclic in every
degree. -/
theorem vanishes_of_contractingHomotopy (H : ChainHomotopy (Hom.id A) Hom.zero) (n : ℕ) :
    A.Vanishes n := by
  rw [vanishes_iff_zero]
  intro x
  have h := LinearMap.congr_fun (H.homologous (n := n)) x
  rw [Hom.homologyMap_id, Hom.homologyMap_zero] at h
  exact h

end ChainHomotopyCalculus

section SmallChainApproximation

universe u v

variable {k : Type u} [CommRing k]
variable {A : AugmentedComplex.{u, v} k}

/-- Reflexivity of `Subcomplex.Approximates`. -/
theorem approximates_refl (T : A.Subcomplex) : Approximates T T where
  le := containedIn_refl T
  reduce_cycle hx _ := ⟨0, T.S.zero_mem, by simpa using hx⟩

/-- Transitivity of `Subcomplex.Approximates`: if `T` approximates `U` and `U` approximates `V`,
then `T` approximates `V`. -/
theorem approximates_trans {T U V : A.Subcomplex}
    (hTU : Approximates T U) (hUV : Approximates U V) : Approximates T V where
  le := containedIn_trans hTU.le hUV.le
  reduce_cycle {n} {x} hxV hxT := by
    have hxU : U.RelativeCycle x := hxT.mono hTU.le
    obtain ⟨y₁, hy₁V, hxy₁⟩ := hUV.reduce_cycle hxV hxU
    have hrel₁ : T.RelativeCycle (x - A.d y₁) := by
      cases n with
      | zero => exact Cycle.degree_zero _
      | succ m =>
        rw [T.relativeCycle_iff, map_sub, A.sq, sub_zero]
        exact (T.relativeCycle_iff x).mp hxT
    obtain ⟨y₂, hy₂U, hxy₂⟩ := hTU.reduce_cycle hxy₁ hrel₁
    refine ⟨y₁ + y₂, V.S.add_mem hy₁V (hUV.le _ hy₂U), ?_⟩
    have hrew : x - A.d (y₁ + y₂) = (x - A.d y₁) - A.d y₂ := by
      rw [map_add]
      abel
    rw [hrew]
    exact hxy₂

/-- **Homotopy-Retract Small-Chain Criterion** (bridging `Homotopy` and `SmallChains`):
if `T ≤ U` and there is an endomorphism `τ : A → A` mapping `U` into `T` together with a chain
homotopy `H : id ≃ τ` preserving both `T` and `U`, then `Approximates T U` holds. -/
theorem approximates_of_homotopy_retract {T U : A.Subcomplex} (hTU : ContainedIn T U)
    (τ : A.Hom A) (hτ : MapsInto U T τ) (H : ChainHomotopy (Hom.id A) τ)
    (hHT : H.PreservesSubcomplex T T) (hHU : H.PreservesSubcomplex U U) :
    Approximates T U where
  le := hTU
  reduce_cycle {n} {x} hxU hxT := by
    refine ⟨H.l x, hHU n hxU, ?_⟩
    cases n with
    | zero =>
      have h0 : x - τ.f x = A.d (H.l x) := H.homotopy_zero x
      have hsub : x - A.d (H.l x) = τ.f x := by rw [← h0]; abel
      rw [hsub]
      exact hτ 0 hxU
    | succ m =>
      have h1 : x - τ.f x = A.d (H.l x) + H.l (A.d x) := H.homotopy_succ x
      have hsub : x - A.d (H.l x) = τ.f x + H.l (A.d x) := by
        rw [sub_eq_iff_eq_add]
        calc
          x = (x - τ.f x) + τ.f x := by abel
          _ = (A.d (H.l x) + H.l (A.d x)) + τ.f x := by rw [h1]
          _ = (τ.f x + H.l (A.d x)) + A.d (H.l x) := by abel
      rw [hsub]
      exact T.S.add_mem (hτ (m + 1) hxU) (hHT m ((T.relativeCycle_iff x).mp hxT))

/-- If `T` approximates `U`, then the relative inclusion `A / T → A / U` is a
quasi-isomorphism. -/
theorem approximates_relativeInclusion_quasiIso {T U : A.Subcomplex} (w : Approximates T U) :
    (relativeInclusion w.le).QuasiIso :=
  relativeMap_quasiIso_of_pair (f := Hom.id A) w.le (hom_quasiIso_id A) w.quasiIso

/-- If `T` approximates `U`, then the quotient complex `U / T` is acyclic. -/
theorem approximates_quotient_acyclic {T U : A.Subcomplex} (w : Approximates T U) (n : ℕ) :
    (nestedSubcomplex T U).quotientComplex.Vanishes n := by
  have hQ : (nestedSubcomplex T U).inclusion.QuasiIso := by
    intro m
    have hcomp : (nestedSubcomplex T U).inclusion =
        (subcomplexMap (T := nestedSubcomplex T U) (U := T) (f := U.inclusion)
          (fun _ _ hx => hx)).compose (inclusionMap w.le) := Hom.ext _ _ fun _ _ => rfl
    rw [hcomp]
    have hIso : (subcomplexMap (T := nestedSubcomplex T U) (U := T) (f := U.inclusion)
        (fun _ _ hx => hx)).QuasiIso := by
      apply Hom.quasiIso_of_bijective
      intro r
      exact ⟨fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : T.complex.M r => z.val) h)),
        fun y => ⟨⟨⟨y.val, w.le r y.property⟩, y.property⟩, rfl⟩⟩
    exact (hIso.comp w.quasiIso) m
  exact quotient_acyclic_of_inclusion_quasiIso (nestedSubcomplex T U) hQ n

/-- If `T` approximates `U`, then `RankOneAt` transfers between `T.complex` and `U.complex`. -/
theorem approximates_rankOneAt_iff {T U : A.Subcomplex} (w : Approximates T U) (n : ℕ) :
    RankOneAt T.complex n ↔ RankOneAt U.complex n :=
  Hom.rank_one_iff w.quasiIso

end SmallChainApproximation

section EulerCharacteristicAndConcentration

universe u v₁ v₂ v₃

variable {k : Type u}

section ConcentratedOverCommRing

variable [CommRing k]
variable {A : AugmentedComplex.{u, v₁} k} {B : AugmentedComplex.{u, v₂} k}
variable {C : AugmentedComplex.{u, v₃} k}

/-- Transport of `RankOneAt` along degreewise homology equivalences. -/
theorem rankOneAt_of_equiv (p : ∀ n, Nonempty (A.H n ≃ₗ[k] B.H n)) {n : ℕ}
    (h : RankOneAt A n) : RankOneAt B n where
  vanishes_elsewhere i hi := by
    have : Subsingleton (A.H i) := vanishes_iff.mp (h.vanishes_elsewhere i hi)
    exact vanishes_iff.mpr (Nonempty.some (p i)).surjective.subsingleton
  rank_one := h.rank_one.map fun e => (Nonempty.some (p n)).symm.trans e

/-- A chain homotopy equivalence preserves `RankOneAt`. -/
theorem rankOneAt_iff_of_chainHomotopyEquiv (e : ChainHomotopyEquiv A B) (n : ℕ) :
    RankOneAt A n ↔ RankOneAt B n :=
  Hom.rank_one_iff e.quasiIso_toFun

/-- Over a nontrivial ring, a `RankOneAt A n` complex does not vanish in degree `n`. -/
theorem not_vanishes_of_rankOneAt [Nontrivial k] {n : ℕ} (h : RankOneAt A n) :
    ¬ A.Vanishes n := by
  intro hV
  have : Subsingleton (A.H n) := vanishes_iff.mp hV
  obtain ⟨e⟩ := h.rank_one
  have : Subsingleton k := e.surjective.subsingleton
  exact false_of_nontrivial_of_subsingleton k

/-- Over a nontrivial ring, the concentration degree of `RankOneAt` is unique. -/
theorem rankOneAt_unique_degree [Nontrivial k] {n m : ℕ}
    (hn : RankOneAt A n) (hm : RankOneAt A m) : n = m := by
  by_contra hne
  exact not_vanishes_of_rankOneAt hn (hm.vanishes_elsewhere n hne)

/-- If `A` is acyclic and `T.complex` has rank-one homology in degree `n`, then `A / T` has
rank-one homology in degree `n + 1`. -/
theorem rankOneAt_pair_shift (T : A.Subcomplex) {n : ℕ}
    (hT : RankOneAt T.complex n) (hA : ∀ i, A.Vanishes i) :
    RankOneAt T.quotientComplex (n + 1) :=
  shift_rank_one T.shortExact hT hA

/-- Mayer–Vietoris degree shift for `RankOneAt`: if `T` and `L` are acyclic and `T ∩ L` is
concentrated in degree `n`, then `T + L` is concentrated in degree `n + 1`. -/
theorem rankOneAt_mayerVietoris_shift (T L : A.Subcomplex) {n : ℕ}
    (hI : RankOneAt (T.inter L).complex n)
    (hT : ∀ i, T.complex.Vanishes i) (hL : ∀ i, L.complex.Vanishes i) :
    RankOneAt (T.plus L).complex (n + 1) :=
  shift_rank_one (T.unionSeq L) hI fun i => vanishes_directSum (hT i) (hL i)

/-- Adding an acyclic direct summand on the right preserves `RankOneAt`. -/
theorem rankOneAt_directSum_left {n : ℕ} (hA : RankOneAt A n) (hB : ∀ i, B.Vanishes i) :
    RankOneAt (A.directSum B) n := by
  have hQ : (directSum.i₁ A B).QuasiIso := by
    intro m
    have hcomp : (directSum.π₁ A B).homologyMap m ∘ₗ (directSum.i₁ A B).homologyMap m =
        LinearMap.id := by
      rw [← Hom.homologyMap_comp, directSum.fst_inl, Hom.homologyMap_id]
    have hcomp' : (directSum.i₁ A B).homologyMap m ∘ₗ (directSum.π₁ A B).homologyMap m =
        LinearMap.id := by
      apply LinearMap.ext
      intro x
      have hsum := LinearMap.congr_fun
        (show (directSum.i₁ A B).homologyMap m ∘ₗ (directSum.π₁ A B).homologyMap m +
          (directSum.i₂ A B).homologyMap m ∘ₗ (directSum.π₂ A B).homologyMap m =
            LinearMap.id from by
          rw [← Hom.homologyMap_comp, ← Hom.homologyMap_comp, ← Hom.homologyMap_add,
            directSum.sum_projections_eq_id, Hom.homologyMap_id]) x
      have hzero : (directSum.π₂ A B).homologyMap m x = 0 := vanishes_iff_zero.mp (hB m) _
      simpa [hzero] using hsum
    have hL : LeftInverse ((directSum.π₁ A B).homologyMap m)
        ((directSum.i₁ A B).homologyMap m) := LinearMap.congr_fun hcomp
    have hR : RightInverse ((directSum.π₁ A B).homologyMap m)
        ((directSum.i₁ A B).homologyMap m) := LinearMap.congr_fun hcomp'
    exact ⟨hL.injective, hR.surjective⟩
  exact (Hom.rank_one_iff hQ).mp hA

/-- Adding an acyclic direct summand on the left preserves `RankOneAt`. -/
theorem rankOneAt_directSum_right {n : ℕ} (hA : ∀ i, A.Vanishes i) (hB : RankOneAt B n) :
    RankOneAt (A.directSum B) n :=
  (Hom.rank_one_iff (directSumSwap_quasiIso B A)).mp (rankOneAt_directSum_left hB hA)

end ConcentratedOverCommRing

section EulerOverField

variable [Field k]
variable {A : AugmentedComplex.{u, v₁} k} {B : AugmentedComplex.{u, v₂} k}
variable {C : AugmentedComplex.{u, v₃} k}

/-- Every acyclic complex over a field has `FiniteHomology`. -/
theorem finiteHomology_of_acyclic (h : ∀ n, A.Vanishes n) : FiniteHomology A :=
  (HasEulerCharacteristic.of_acyclic h).toFiniteHomology

/-- A contractible complex over a field has Euler characteristic `0`. -/
theorem hasEulerCharacteristic_of_contractingHomotopy
    (H : ChainHomotopy (Hom.id A) Hom.zero) : HasEulerCharacteristic A 0 :=
  HasEulerCharacteristic.of_acyclic (vanishes_of_contractingHomotopy H)

/-- Euler characteristic is invariant under chain homotopy equivalence. -/
theorem hasEulerCharacteristic_iff_of_chainHomotopyEquiv (e : ChainHomotopyEquiv A B) (d : ℤ) :
    HasEulerCharacteristic A d ↔ HasEulerCharacteristic B d :=
  HasEulerCharacteristic.iff_quasiIso e.quasiIso_toFun

/-- If `T` approximates `U`, then `T.complex` and `U.complex` have the same Euler characteristic. -/
theorem hasEulerCharacteristic_iff_of_approximates {T U : A.Subcomplex}
    (w : Approximates T U) (d : ℤ) :
    HasEulerCharacteristic T.complex d ↔ HasEulerCharacteristic U.complex d :=
  HasEulerCharacteristic.iff_quasiIso w.quasiIso

/-- Recovering the right summand's Euler characteristic from a direct sum. -/
theorem hasEulerCharacteristic_right_of_directSum {d e : ℤ}
    (hAB : HasEulerCharacteristic (A.directSum B) d) (hA : HasEulerCharacteristic A e) :
    HasEulerCharacteristic B (d - e) := by
  have hBA : HasEulerCharacteristic (B.directSum A) d :=
    (HasEulerCharacteristic.iff_quasiIso (directSumSwap_quasiIso A B)).mp hAB
  exact HasEulerCharacteristic.left_of_directSum hBA hA

/-- Subcomplex pair additivity of Euler characteristic: `χ(A) = χ(T) + χ(A / T)`. -/
theorem hasEulerCharacteristic_of_pair (T : A.Subcomplex) {d e : ℤ}
    (hT : HasEulerCharacteristic T.complex d) (hQ : HasEulerCharacteristic T.quotientComplex e) :
    HasEulerCharacteristic A (d + e) :=
  HasEulerCharacteristic.middle_of_shortExact T.shortExact hT hQ

/-- Quotient Euler characteristic from ambient and subcomplex: `χ(A / T) = χ(A) - χ(T)`. -/
theorem hasEulerCharacteristic_quotient_of_pair (T : A.Subcomplex) {d e : ℤ}
    (hT : HasEulerCharacteristic T.complex d) (hA : HasEulerCharacteristic A e) :
    HasEulerCharacteristic T.quotientComplex (e - d) :=
  HasEulerCharacteristic.right_of_shortExact T.shortExact hT hA

/-- **Mayer–Vietoris Inclusion–Exclusion Euler Characteristic Formula**:
for subcomplexes `T, L` of `A`, `χ(T + L) = χ(T) + χ(L) - χ(T ∩ L)`. -/
theorem hasEulerCharacteristic_mayerVietoris_union (T L : A.Subcomplex) {d e c : ℤ}
    (hT : HasEulerCharacteristic T.complex d) (hL : HasEulerCharacteristic L.complex e)
    (hI : HasEulerCharacteristic (T.inter L).complex c) :
    HasEulerCharacteristic (T.plus L).complex (d + e - c) :=
  HasEulerCharacteristic.right_of_shortExact (T.unionSeq L) hI
    (HasEulerCharacteristic.directSum hT hL)

/-- Recovering the intersection Euler characteristic from `T`, `L`, and `T + L`:
`χ(T ∩ L) = χ(T) + χ(L) - χ(T + L)`. -/
theorem hasEulerCharacteristic_mayerVietoris_inter (T L : A.Subcomplex) {d e u : ℤ}
    (hT : HasEulerCharacteristic T.complex d) (hL : HasEulerCharacteristic L.complex e)
    (hU : HasEulerCharacteristic (T.plus L).complex u) :
    HasEulerCharacteristic (T.inter L).complex (d + e - u) :=
  HasEulerCharacteristic.left_of_shortExact (T.unionSeq L)
    (HasEulerCharacteristic.directSum hT hL) hU

/-- Every `RankOneAt A n` complex over a field has `FiniteHomology`. -/
theorem finiteHomology_of_rankOneAt {n : ℕ} (h : RankOneAt A n) : FiniteHomology A where
  finite i := by
    by_cases hi : i = n
    · subst hi
      obtain ⟨e⟩ := h.rank_one
      exact Module.Finite.equiv e.symm
    · have : Subsingleton (A.H i) := vanishes_iff.mp (h.vanishes_elsewhere i hi)
      infer_instance
  eventually_vanishes := eventually_atTop.mpr ⟨n + 1, fun i hi =>
    h.vanishes_elsewhere i (by omega)⟩

/-- Exact formula for the partial Euler sum of a `RankOneAt A n` complex over a field. -/
theorem partialEulerSum_of_rankOneAt {n : ℕ} (h : RankOneAt A n) (m : ℕ) :
    A.partialEulerSum m = if n ≤ m then (-1 : ℤ) ^ n else 0 := by
  induction m with
  | zero =>
    by_cases hn : n = 0
    · subst hn
      obtain ⟨e⟩ := h.rank_one
      simp [partialEulerSum, e.finrank_eq]
    · have : Subsingleton (A.H 0) := vanishes_iff.mp (h.vanishes_elsewhere 0 (Ne.symm hn))
      have hle : ¬ n ≤ 0 := by omega
      simp [partialEulerSum, hle, Module.finrank_zero_of_subsingleton]
  | succ m ih =>
    rw [partialEulerSum, ih]
    by_cases hm : m + 1 = n
    · subst hm
      obtain ⟨e⟩ := h.rank_one
      have hnot : ¬ (m + 1) ≤ m := by omega
      simp [hnot, e.finrank_eq]
    · have : Subsingleton (A.H (m + 1)) := vanishes_iff.mp (h.vanishes_elsewhere (m + 1) hm)
      have hiff : n ≤ m + 1 ↔ n ≤ m := by omega
      simp [hiff, Module.finrank_zero_of_subsingleton]

/-- **Concentrated-Homology Euler Characteristic Theorem** (bridging `ConcentratedHomology`
and `EulerCharacteristic`): every `RankOneAt A n` complex over a field `k` has Euler
characteristic `(-1 : ℤ) ^ n`. -/
theorem hasEulerCharacteristic_of_rankOneAt {n : ℕ} (h : RankOneAt A n) :
    HasEulerCharacteristic A ((-1 : ℤ) ^ n) where
  toFiniteHomology := finiteHomology_of_rankOneAt h
  eventually_eq := eventually_atTop.mpr ⟨n, fun m hm => by
    simp [partialEulerSum_of_rankOneAt h m, hm]⟩

/-- Shifting a concentrated complex across an acyclic middle negates its Euler characteristic. -/
theorem hasEulerCharacteristic_shift_rankOne {f : A.Hom B} {g : B.Hom C}
    (s : ShortExact f g) {n : ℕ} (hA : RankOneAt A n) (hB : ∀ i, B.Vanishes i) :
    HasEulerCharacteristic C ((-1 : ℤ) ^ (n + 1)) :=
  hasEulerCharacteristic_of_rankOneAt (shift_rank_one s hA hB)

/-- Every contractible topological space has augmented singular Euler characteristic `0`
over any field `k`. -/
theorem hasEulerCharacteristic_contractible_space {X : Type*} [TopologicalSpace X]
    [ContractibleSpace X] :
    HasEulerCharacteristic (AugmentedSingular.chain k X) 0 :=
  HasEulerCharacteristic.of_acyclic fun _ => AugmentedSingular.Suspension.contractible_vanishes

/-- Every empty topological space has augmented singular Euler characteristic `1`
over any field `k`. -/
theorem hasEulerCharacteristic_empty_space {X : Type*} [TopologicalSpace X] [IsEmpty X] :
    HasEulerCharacteristic (AugmentedSingular.chain k X) 1 := by
  simpa using hasEulerCharacteristic_of_rankOneAt (k := k)
    (AugmentedSingular.Suspension.empty (k := k) (X := X))

/-- **Topological Suspension Euler Characteristic Theorem**: if `X` is covered by the interiors of
two acyclic subsets `A, B` whose intersection has rank-one homology in degree `n`, then `X` has
augmented singular Euler characteristic `(-1) ^ (n + 1)`. -/
theorem hasEulerCharacteristic_suspension {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hcov : Set.univ ⊆ interior U ∪ interior V)
    (hU : ∀ i, (AugmentedSingular.chain k U).Vanishes i)
    (hV : ∀ i, (AugmentedSingular.chain k V).Vanishes i)
    {n : ℕ} (hUV : RankOneAt (AugmentedSingular.chain k ↥(U ∩ V)) n) :
    HasEulerCharacteristic (AugmentedSingular.chain k X) ((-1 : ℤ) ^ (n + 1)) :=
  hasEulerCharacteristic_of_rankOneAt
    (AugmentedSingular.Suspension.suspension hcov hU hV hUV)

/-- Suspension over a cover by two contractible subsets raises `RankOneAt` by one degree. -/
theorem rankOneAt_of_contractible_cover {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hcov : Set.univ ⊆ interior U ∪ interior V)
    [ContractibleSpace U] [ContractibleSpace V]
    {n : ℕ} (hUV : RankOneAt (AugmentedSingular.chain k ↥(U ∩ V)) n) :
    RankOneAt (AugmentedSingular.chain k X) (n + 1) :=
  AugmentedSingular.Suspension.suspension hcov
    (fun _ => AugmentedSingular.Suspension.contractible_vanishes)
    (fun _ => AugmentedSingular.Suspension.contractible_vanishes) hUV

end EulerOverField

end EulerCharacteristicAndConcentration

/-- **Section 2 Bundled Package**: unifies chain homotopy equivalence, small-chain approximation,
Euler characteristic, and concentrated homology over a field `k`. -/
structure HomotopySmallChainsEulerConcentrationPackage {k : Type*} [Field k]
    {A : AugmentedComplex k} (T U : A.Subcomplex) (n : ℕ) : Prop where
  /-- Small-chain approximation `T ≤ U`. -/
  approximates : Approximates T U
  /-- Inclusion `T → U` is a quasi-isomorphism. -/
  inclusion_quasiIso : (inclusionMap approximates.le).QuasiIso
  /-- Relative quotient map `A / T → A / U` is a quasi-isomorphism. -/
  relative_quasiIso : (relativeInclusion approximates.le).QuasiIso
  /-- `T` and `U` agree on `RankOneAt · n`. -/
  rankOne_iff : RankOneAt T.complex n ↔ RankOneAt U.complex n
  /-- `T` and `U` agree on Euler characteristic `(-1)^n`. -/
  euler_iff : HasEulerCharacteristic T.complex ((-1 : ℤ) ^ n) ↔
    HasEulerCharacteristic U.complex ((-1 : ℤ) ^ n)
  /-- Concentration in degree `n` on `T` determines Euler characteristic `(-1)^n` on `U`. -/
  rankOne_implies_euler : RankOneAt T.complex n →
    HasEulerCharacteristic U.complex ((-1 : ℤ) ^ n)

/-- Every small-chain approximation `w : Approximates T U` over a field induces
`HomotopySmallChainsEulerConcentrationPackage T U n`. -/
theorem homotopySmallChainsEulerConcentrationPackage_of_approximates {k : Type*} [Field k]
    {A : AugmentedComplex k} {T U : A.Subcomplex} (w : Approximates T U) (n : ℕ) :
    HomotopySmallChainsEulerConcentrationPackage T U n where
  approximates := w
  inclusion_quasiIso := w.quasiIso
  relative_quasiIso := approximates_relativeInclusion_quasiIso w
  rankOne_iff := approximates_rankOneAt_iff w n
  euler_iff := hasEulerCharacteristic_iff_of_approximates w ((-1 : ℤ) ^ n)
  rankOne_implies_euler hT :=
    hasEulerCharacteristic_of_rankOneAt ((approximates_rankOneAt_iff w n).mp hT)

end HomotopySmallChainsEulerConcentration

/-!
## Section 3: Face-System Complexes, Support Subcomplexes & Coefficient Change
-/

section FaceSystemSupportCoefficient

section FaceSystemMorphismsAndSubSystems

universe u v w w'

/-- A morphism of face systems commuting with all face operators. -/
structure FaceSystemHom (A : FaceSystem.{u}) (B : FaceSystem.{v}) where
  /-- Degreewise map on cells. -/
  toFun : ∀ n, A.C n → B.C n
  /-- Compatibility with face operators. -/
  map_face : ∀ n (i : Fin (n + 1)) (x : A.C (n + 1)),
    B.face i (toFun (n + 1) x) = toFun n (A.face i x)

/-- Identity morphism of a face system. -/
def FaceSystemHom.id (A : FaceSystem.{u}) : FaceSystemHom A A where
  toFun _ := _root_.id
  map_face _ _ _ := rfl

/-- Composition of face-system morphisms. -/
def FaceSystemHom.comp {A : FaceSystem.{u}} {B : FaceSystem.{v}} {C : FaceSystem.{w}}
    (φ : FaceSystemHom A B) (ψ : FaceSystemHom B C) : FaceSystemHom A C where
  toFun n := ψ.toFun n ∘ φ.toFun n
  map_face n i x := by
    change C.face i (ψ.toFun (n + 1) (φ.toFun (n + 1) x)) = ψ.toFun n (φ.toFun n (A.face i x))
    rw [ψ.map_face, φ.map_face]

/-- Induced chain map `(A.chain k).Hom (B.chain k)` of a `FaceSystemHom`. -/
def FaceSystemHom.toChainHom {A : FaceSystem.{u}} {B : FaceSystem.{v}}
    (k : Type w) [CommRing k] (φ : FaceSystemHom A B) :
    (A.chain k).Hom (B.chain k) :=
  FaceSystem.map (k := k) φ.map_face

/-- Action of `FaceSystemHom.toChainHom` on a basis cell. -/
theorem FaceSystemHom.toChainHom_basis {A : FaceSystem.{u}} {B : FaceSystem.{v}}
    (k : Type w) [CommRing k] (φ : FaceSystemHom A B) {n : ℕ} (x : A.C n) :
    (φ.toChainHom k).f (basisVector x) = basisVector (φ.toFun n x) :=
  FaceSystem.map_on x

/-- Functoriality of `FaceSystemHom.toChainHom` on the identity morphism. -/
theorem FaceSystemHom.toChainHom_id (A : FaceSystem.{u}) (k : Type w) [CommRing k] :
    (FaceSystemHom.id A).toChainHom k = Hom.id (A.chain k) := by
  apply Hom.ext
  intro n
  exact LinearMap.congr_fun (FaceSystem.ext_chainMap fun x => by
    rw [FaceSystemHom.toChainHom_basis]
    rfl)

/-- Functoriality of `FaceSystemHom.toChainHom` on compositions. -/
theorem FaceSystemHom.toChainHom_comp {A : FaceSystem.{u}} {B : FaceSystem.{v}}
    {C : FaceSystem.{w}} (k : Type w') [CommRing k]
    (φ : FaceSystemHom A B) (ψ : FaceSystemHom B C) :
    (φ.comp ψ).toChainHom k = (φ.toChainHom k).compose (ψ.toChainHom k) := by
  apply Hom.ext
  intro n
  exact LinearMap.congr_fun (FaceSystem.ext_chainMap fun x => by
    change ((φ.comp ψ).toChainHom k).f (basisVector x) =
      (ψ.toChainHom k).f ((φ.toChainHom k).f (basisVector x))
    rw [FaceSystemHom.toChainHom_basis, FaceSystemHom.toChainHom_basis,
      FaceSystemHom.toChainHom_basis]
    rfl)

/-- An isomorphism (equivalence) of face systems. -/
structure FaceSystemEquiv (A : FaceSystem.{u}) (B : FaceSystem.{v}) where
  /-- Forward face-system morphism. -/
  toHom : FaceSystemHom A B
  /-- Inverse face-system morphism. -/
  invHom : FaceSystemHom B A
  /-- Left inverse identity on cells. -/
  left_inv : ∀ n (x : A.C n), invHom.toFun n (toHom.toFun n x) = x
  /-- Right inverse identity on cells. -/
  right_inv : ∀ n (y : B.C n), toHom.toFun n (invHom.toFun n y) = y

/-- A `FaceSystemEquiv` induces a quasi-isomorphism on chains over any commutative ring `k`. -/
theorem FaceSystemEquiv.toChainHom_quasiIso {A : FaceSystem.{u}} {B : FaceSystem.{v}}
    (k : Type w) [CommRing k] (e : FaceSystemEquiv A B) :
    (e.toHom.toChainHom k).QuasiIso := by
  have hL : (e.toHom.toChainHom k).compose (e.invHom.toChainHom k) = Hom.id (A.chain k) := by
    rw [← FaceSystemHom.toChainHom_comp]
    apply Hom.ext
    intro n
    exact LinearMap.congr_fun (FaceSystem.ext_chainMap fun x => by
      rw [FaceSystemHom.toChainHom_basis]
      change basisVector (e.invHom.toFun n (e.toHom.toFun n x)) = basisVector x
      rw [e.left_inv])
  have hR : (e.invHom.toChainHom k).compose (e.toHom.toChainHom k) = Hom.id (B.chain k) := by
    rw [← FaceSystemHom.toChainHom_comp]
    apply Hom.ext
    intro n
    exact LinearMap.congr_fun (FaceSystem.ext_chainMap fun y => by
      rw [FaceSystemHom.toChainHom_basis]
      change basisVector (e.toHom.toFun n (e.invHom.toFun n y)) = basisVector y
      rw [e.right_inv])
  apply Hom.quasiIso_of_bijective
  intro n
  have hL' : LeftInverse ((e.invHom.toChainHom k).f (n := n))
      ((e.toHom.toChainHom k).f (n := n)) := fun x =>
    congrArg (fun (T : (A.chain k).Hom (A.chain k)) => T.f x) hL
  have hR' : RightInverse ((e.invHom.toChainHom k).f (n := n))
      ((e.toHom.toChainHom k).f (n := n)) := fun y =>
    congrArg (fun (T : (B.chain k).Hom (B.chain k)) => T.f y) hR
  exact ⟨hL'.injective, hR'.surjective⟩

/-- Cell-level sub-face-system determined by a face-closed family of cell subsets `P`. -/
def subFaceSystem (A : FaceSystem.{u}) (P : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n)) : FaceSystem.{u} where
  C n := ↥(P n)
  face i x := ⟨A.face i x.val, hP _ i x.property⟩
  face_comm i j x := Subtype.ext (A.face_comm i j x.val)

/-- Canonical face-system inclusion from `subFaceSystem A P hP` into `A`. -/
def subFaceSystemHom (A : FaceSystem.{u}) (P : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n)) :
    FaceSystemHom (subFaceSystem A P hP) A where
  toFun _ x := x.val
  map_face _ _ _ := rfl

/-- Canonical chain map from the sub-face-system chain complex into `(SupportedOn P hP).complex`. -/
def subFaceSystemToSupported (A : FaceSystem.{u}) (k : Type w) [CommRing k]
    (P : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n)) :
    ((subFaceSystem A P hP).chain k).Hom (SupportedOn (k := k) P hP).complex where
  f := ((subFaceSystemHom A P hP).toChainHom k).f.codRestrict (carrier (P _)) fun x =>
    FaceSystem.mem_of_support ((subFaceSystemHom A P hP).toChainHom k).f (carrier (P _))
      (fun a => by
        rw [FaceSystemHom.toChainHom_basis]
        exact FaceSystem.basis_mem_support (P _) a.property) x
  comm x := Subtype.ext (((subFaceSystemHom A P hP).toChainHom k).comm x)

/-- **Sub-Face-System / Support Identification Theorem** (bridging `FaceSystem.Complex`,
`FaceSystem.Support`, and `AugmentedComplex.Subcomplex`): the chain complex of
`subFaceSystem A P hP` is canonically bijective in every degree (hence quasi-isomorphic) to
`(SupportedOn P hP).complex`. -/
theorem subFaceSystemToSupported_quasiIso (A : FaceSystem.{u}) (k : Type w) [CommRing k]
    (P : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n)) :
    (subFaceSystemToSupported A k P hP).QuasiIso := by
  apply Hom.quasiIso_of_bijective
  intro n
  let e : (SupportedOn (k := k) P hP).complex.M n ≃ₗ[k] ((subFaceSystem A P hP).chain k).M n :=
    Finsupp.supportedEquivFinsupp (P n)
  have heq : (subFaceSystemToSupported A k P hP).f (n := n) = e.symm.toLinearMap := by
    apply FaceSystem.ext_chainMap
    intro a
    apply e.injective
    change e ((subFaceSystemToSupported A k P hP).f (basisVector a)) = e (e.symm (basisVector a))
    rw [e.apply_symm_apply]
    apply Finsupp.ext
    intro b
    let lhs : A.C n →₀ k := ((subFaceSystemToSupported A k P hP).f (basisVector a)).val
    have hval : lhs = Finsupp.single a.val (1 : k) :=
      FaceSystemHom.toChainHom_basis k (subFaceSystemHom A P hP) a
    change lhs b.val = (Finsupp.single a (1 : k)) b
    rw [hval]
    by_cases hab : a = b
    · subst hab
      simp
    · have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      simp [hab, hne]
  rw [heq]
  exact e.symm.bijective

/-- Homology equivalence between a sub-face-system and its `SupportedOn` subcomplex. -/
def subFaceSystemHomologyEquiv (A : FaceSystem.{u}) (k : Type w) [CommRing k]
    (P : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n)) (n : ℕ) :
    ((subFaceSystem A P hP).chain k).H n ≃ₗ[k] (SupportedOn (k := k) P hP).complex.H n :=
  (subFaceSystemToSupported A k P hP).equiv (subFaceSystemToSupported_quasiIso A k P hP n)

end FaceSystemMorphismsAndSubSystems

section SupportSubcomplexAlgebra

universe u v w

variable {A : FaceSystem.{u}} {B : FaceSystem.{v}} {k : Type w} [CommRing k]

/-- Monotonicity of `SupportedOn` with respect to cell-set inclusion. -/
theorem supportedOn_mono {P Q : ∀ n, Set (A.C n)}
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (Q (n + 1)) (Q n))
    (hPQ : ∀ n, P n ⊆ Q n) :
    ContainedIn (SupportedOn (k := k) P hP) (SupportedOn (k := k) Q hQ) :=
  fun n => FaceSystem.mono (P n) (Q n) (hPQ n)

/-- Intersection of two face-closed cell families is face-closed. -/
theorem face_closed_inter {P Q : ∀ n, Set (A.C n)}
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (Q (n + 1)) (Q n)) :
    ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1) ∩ Q (n + 1)) (P n ∩ Q n) :=
  fun n i _ hx => ⟨hP n i hx.1, hQ n i hx.2⟩

/-- Union of two face-closed cell families is face-closed. -/
theorem face_closed_union {P Q : ∀ n, Set (A.C n)}
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (Q (n + 1)) (Q n)) :
    ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1) ∪ Q (n + 1)) (P n ∪ Q n) :=
  fun n i _ hx => hx.elim (fun h => Or.inl (hP n i h)) (fun h => Or.inr (hQ n i h))

/-- `SupportedOn` sends cell-set intersections to subcomplex intersections. -/
theorem supportedOn_inter {P Q : ∀ n, Set (A.C n)}
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (Q (n + 1)) (Q n)) :
    (SupportedOn (k := k) P hP).inter (SupportedOn (k := k) Q hQ) =
      SupportedOn (k := k) (fun n => P n ∩ Q n) (face_closed_inter hP hQ) :=
  Subcomplex.ext _ _ fun n => (FaceSystem.masked (k := k) (P n) (Q n)).symm

/-- `SupportedOn` sends cell-set unions to subcomplex sums. -/
theorem supportedOn_union {P Q : ∀ n, Set (A.C n)}
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (Q (n + 1)) (Q n)) :
    (SupportedOn (k := k) P hP).plus (SupportedOn (k := k) Q hQ) =
      SupportedOn (k := k) (fun n => P n ∪ Q n) (face_closed_union hP hQ) :=
  Subcomplex.ext _ _ fun n => (FaceSystem.carrier_union (k := k) (P n) (Q n)).symm

/-- `SupportedOn` of `Set.univ` is the top subcomplex. -/
theorem supportedOn_univ (A : FaceSystem.{u}) (k : Type w) [CommRing k] :
    SupportedOn (A := A) (k := k) (fun _ => Set.univ) (fun _ _ _ _ => trivial) =
      subcomplexTop (A.chain k) :=
  Subcomplex.ext _ _ fun _ => FaceSystem.support_univ (A := A) (k := k)

/-- `SupportedOn` of `∅` is the bottom subcomplex. -/
theorem supportedOn_empty (A : FaceSystem.{u}) (k : Type w) [CommRing k] :
    SupportedOn (A := A) (k := k) (fun _ => ∅) (fun _ _ _ hx => False.elim hx) =
      subcomplexBot (A.chain k) :=
  Subcomplex.ext _ _ fun _ => FaceSystem.support_empty (A := A) (k := k)

/-- A `FaceSystemHom` mapping cells in `P` into `Q` induces `MapsInto` on `SupportedOn`. -/
theorem FaceSystemHom.mapsInto_supportedOn (φ : FaceSystemHom A B)
    {P : ∀ n, Set (A.C n)} {Q : ∀ n, Set (B.C n)}
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (B.face i) (Q (n + 1)) (Q n))
    (hPQ : ∀ n, MapsTo (φ.toFun n) (P n) (Q n)) :
    MapsInto (SupportedOn (k := k) P hP) (SupportedOn (k := k) Q hQ) (φ.toChainHom k) := by
  intro n
  refine FaceSystem.maps_support (P n) (φ.toChainHom k).f (carrier (Q n)) fun x hx => ?_
  rw [FaceSystemHom.toChainHom_basis]
  exact FaceSystem.basis_mem_support (Q n) (hPQ n hx)

/-- **Basis-Level Small-Chain Approximation Criterion** (bridging `FaceSystem.Support`,
`Homotopy`, and `SmallChains`): if `P ⊆ Q`, an endomorphism `τ` sends basis cells in `Q` into
`carrier P`, and a homotopy `H : id ≃ τ` preserves `carrier P` and `carrier Q` on basis cells,
then `SupportedOn P hP` approximates `SupportedOn Q hQ`. -/
theorem supportedOn_approximates_of_basis_homotopy {P Q : ∀ n, Set (A.C n)}
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (Q (n + 1)) (Q n))
    (hPQ : ∀ n, P n ⊆ Q n)
    (τ : (A.chain k).Hom (A.chain k))
    (hτ : ∀ n (x : A.C n), x ∈ Q n → τ.f (basisVector x) ∈ carrier (P n))
    (H : ChainHomotopy (Hom.id (A.chain k)) τ)
    (hHP : ∀ n (x : A.C n), x ∈ P n → H.l (basisVector x) ∈ carrier (P (n + 1)))
    (hHQ : ∀ n (x : A.C n), x ∈ Q n → H.l (basisVector x) ∈ carrier (Q (n + 1))) :
    Approximates (SupportedOn (k := k) P hP) (SupportedOn (k := k) Q hQ) :=
  approximates_of_homotopy_retract (supportedOn_mono hP hQ hPQ) τ
    (fun n => FaceSystem.maps_support (Q n) τ.f (carrier (P n)) (hτ n)) H
    (fun n => FaceSystem.maps_support (P n) H.l (carrier (P (n + 1))) (hHP n))
    (fun n => FaceSystem.maps_support (Q n) H.l (carrier (Q (n + 1))) (hHQ n))

/-- Euler characteristic Mayer–Vietoris union law for face-closed support subcomplexes over a
field `k`. -/
theorem supportedOn_eulerCharacteristic_union {K : Type w} [Field K]
    {P Q : ∀ n, Set (A.C n)}
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (Q (n + 1)) (Q n))
    {d e c : ℤ}
    (χP : HasEulerCharacteristic (SupportedOn (k := K) P hP).complex d)
    (χQ : HasEulerCharacteristic (SupportedOn (k := K) Q hQ).complex e)
    (χPQ : HasEulerCharacteristic
      (SupportedOn (k := K) (fun n => P n ∩ Q n) (face_closed_inter hP hQ)).complex c) :
    HasEulerCharacteristic
      (SupportedOn (k := K) (fun n => P n ∪ Q n) (face_closed_union hP hQ)).complex
      (d + e - c) := by
  rw [← supportedOn_union hP hQ]
  rw [← supportedOn_inter hP hQ] at χPQ
  exact hasEulerCharacteristic_mayerVietoris_union
    (SupportedOn (k := K) P hP) (SupportedOn (k := K) Q hQ) χP χQ χPQ

end SupportSubcomplexAlgebra

section CoefficientChangeFunctor

universe u v w₁ w₂ w₃

/-- Coefficient change along the identity ring homomorphism is the identity linear map. -/
theorem changeCoefficients_id (A : FaceSystem.{u}) (k : Type w₁) [CommRing k] (n : ℕ) :
    changeCoefficients A (RingHom.id k) n = LinearMap.id := by
  apply FaceSystem.ext_chainMap
  intro a
  exact changeCoefficients_basis A (RingHom.id k) a

/-- Composition law for coefficient change along composable ring homomorphisms. -/
theorem changeCoefficients_comp (A : FaceSystem.{u})
    {k : Type w₁} {K : Type w₂} {L : Type w₃} [CommRing k] [CommRing K] [CommRing L]
    (f : k →+* K) (g : K →+* L) (n : ℕ) (x : (A.chain k).M n) :
    changeCoefficients A (g.comp f) n x =
      changeCoefficients A g n (changeCoefficients A f n x) :=
  Finsupp.ext fun _ => rfl

/-- Coefficient change preserves boundaries. -/
theorem changeCoefficients_boundary (A : FaceSystem.{u})
    {k : Type w₁} {K : Type w₂} [CommRing k] [CommRing K]
    (f : k →+* K) {n : ℕ} {x : (A.chain k).M n} (hx : (A.chain k).IsBoundary x) :
    (A.chain K).IsBoundary (changeCoefficients A f n x) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨changeCoefficients A f (n + 1) y, changeCoefficients_comm A f y⟩

/-- Naturality of coefficient change with respect to `FaceSystemHom`. -/
theorem changeCoefficients_natural {A : FaceSystem.{u}} {B : FaceSystem.{v}}
    {k : Type w₁} {K : Type w₂} [CommRing k] [CommRing K]
    (f : k →+* K) (φ : FaceSystemHom A B) (n : ℕ) (x : (A.chain k).M n) :
    changeCoefficients B f n ((φ.toChainHom k).f x) =
      (φ.toChainHom K).f (changeCoefficients A f n x) := by
  let p : (A.chain k).M n →ₛₗ[f] (B.chain K).M n :=
    (changeCoefficients B f n).comp (φ.toChainHom k).f
  let q : (A.chain k).M n →ₛₗ[f] (B.chain K).M n :=
    (φ.toChainHom K).f.comp (changeCoefficients A f n)
  suffices h : p = q from DFunLike.congr_fun h x
  apply Finsupp.lhom_ext
  intro a r
  have h1 : Finsupp.single a r = r • (basisVector a : (A.chain k).M n) := by
    rw [basisVector, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smulₛₗ, map_smulₛₗ]
  congr 1
  change changeCoefficients B f n ((φ.toChainHom k).f (basisVector a)) =
    (φ.toChainHom K).f (changeCoefficients A f n (basisVector a))
  rw [FaceSystemHom.toChainHom_basis, changeCoefficients_basis, changeCoefficients_basis,
    FaceSystemHom.toChainHom_basis]

/-- Coefficient change preserves support carriers `carrier S`. -/
theorem changeCoefficients_mem_carrier (A : FaceSystem.{u})
    {k : Type w₁} {K : Type w₂} [CommRing k] [CommRing K]
    (f : k →+* K) {n : ℕ} (S : Set (A.C n)) {x : (A.chain k).M n} (hx : x ∈ carrier S) :
    changeCoefficients A f n x ∈ carrier S := by
  rw [carrier_def] at hx ⊢
  intro a ha
  apply hx
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at ha ⊢
  intro hzero
  apply ha
  let x' : A.C n →₀ k := x
  have hx0 : x' a = 0 := hzero
  change f (x' a) = 0
  rw [hx0, map_zero]

/-- Semilinear map induced on homology by coefficient change `f : k →+* K`. -/
def changeCoefficientsHomology (A : FaceSystem.{u})
    {k : Type w₁} {K : Type w₂} [CommRing k] [CommRing K]
    (f : k →+* K) (n : ℕ) : (A.chain k).H n →ₛₗ[f] (A.chain K).H n :=
  ((A.chain k).boundary n).liftQ
    ((((A.chain K).boundary n).mkQ).comp
      (((changeCoefficients A f n).comp ((A.chain k).Z n).subtype).codRestrict
        ((A.chain K).Z n) fun x => cycle_changeCoefficients A f x.property))
    (fun x hx => by
      change homologyClass (changeCoefficients A f n x.val)
        (cycle_changeCoefficients A f x.property) = 0
      exact (class_zero _).mpr (changeCoefficients_boundary A f hx))

/-- Explicit action of `changeCoefficientsHomology` on a homology class. -/
theorem changeCoefficientsHomology_class (A : FaceSystem.{u})
    {k : Type w₁} {K : Type w₂} [CommRing k] [CommRing K]
    (f : k →+* K) {n : ℕ} {x : (A.chain k).M n} (hx : (A.chain k).Cycle x) :
    changeCoefficientsHomology A f n (homologyClass x hx) =
      homologyClass (changeCoefficients A f n x) (cycle_changeCoefficients A f hx) :=
  rfl

/-- Functoriality of `changeCoefficientsHomology` on compositions of ring homomorphisms. -/
theorem changeCoefficientsHomology_comp (A : FaceSystem.{u})
    {k : Type w₁} {K : Type w₂} {L : Type w₃} [CommRing k] [CommRing K] [CommRing L]
    (f : k →+* K) (g : K →+* L) (n : ℕ) (x : (A.chain k).H n) :
    changeCoefficientsHomology A (g.comp f) n x =
      changeCoefficientsHomology A g n (changeCoefficientsHomology A f n x) := by
  obtain ⟨z, hz, rfl⟩ := eq_class x
  rw [changeCoefficientsHomology_class, changeCoefficientsHomology_class,
    changeCoefficientsHomology_class, class_eq]
  rw [changeCoefficients_comp A f g n z, sub_self]
  exact IsBoundary.zero

/-- Naturality of `changeCoefficientsHomology` with respect to `FaceSystemHom`. -/
theorem changeCoefficientsHomology_natural {A : FaceSystem.{u}} {B : FaceSystem.{v}}
    {k : Type w₁} {K : Type w₂} [CommRing k] [CommRing K]
    (f : k →+* K) (φ : FaceSystemHom A B) (n : ℕ) (x : (A.chain k).H n) :
    changeCoefficientsHomology B f n ((φ.toChainHom k).homologyMap n x) =
      (φ.toChainHom K).homologyMap n (changeCoefficientsHomology A f n x) := by
  obtain ⟨z, hz, rfl⟩ := eq_class x
  rw [Hom.homologyMap_class, changeCoefficientsHomology_class, changeCoefficientsHomology_class,
    Hom.homologyMap_class, class_eq, changeCoefficients_natural, sub_self]
  exact IsBoundary.zero

/-- A ring isomorphism `e : k ≃+* K` transfers homology vanishing of a face system. -/
theorem vanishes_iff_of_ringEquiv (A : FaceSystem.{u})
    {k : Type w₁} {K : Type w₂} [CommRing k] [CommRing K]
    (e : k ≃+* K) (n : ℕ) :
    (A.chain k).Vanishes n ↔ (A.chain K).Vanishes n := by
  have transfer : ∀ {R : Type w₁} {S : Type w₂} [CommRing R] [CommRing S] (φ : R ≃+* S),
      (A.chain R).Vanishes n → (A.chain S).Vanishes n := by
    intro R S _ _ φ hR y hy
    have hcy : (A.chain R).Cycle (changeCoefficients A φ.symm.toRingHom n y) :=
      cycle_changeCoefficients A φ.symm.toRingHom hy
    have hbd := changeCoefficients_boundary A φ.toRingHom (hR _ hcy)
    have hid : changeCoefficients A φ.toRingHom n
        (changeCoefficients A φ.symm.toRingHom n y) = y := by
      rw [← changeCoefficients_comp]
      have hc : φ.toRingHom.comp φ.symm.toRingHom = RingHom.id S := by
        ext r; exact φ.apply_symm_apply r
      rw [hc, changeCoefficients_id]
      rfl
    rwa [hid] at hbd
  exact ⟨transfer e, fun hK => by
    have hcy : ∀ x : (A.chain k).M n, (A.chain k).Cycle x → (A.chain k).IsBoundary x := by
      intro x hx
      have hbd := changeCoefficients_boundary A e.symm.toRingHom
        (hK _ (cycle_changeCoefficients A e.toRingHom hx))
      have hid : changeCoefficients A e.symm.toRingHom n
          (changeCoefficients A e.toRingHom n x) = x := by
        rw [← changeCoefficients_comp]
        have hc : e.symm.toRingHom.comp e.toRingHom = RingHom.id k := by
          ext r; exact e.symm_apply_apply r
        rw [hc, changeCoefficients_id]
        rfl
      rwa [hid] at hbd
    exact hcy⟩

/-- Global integral acyclicity criterion: rational acyclicity plus modular acyclicity for all
positive moduli implies integral acyclicity in every degree. -/
theorem integral_vanishing_all (A : FaceSystem.{u})
    (hQ : ∀ n, (A.chain ℚ).Vanishes n)
    (hMod : ∀ r, 0 < r → ∀ n, (A.chain (ZMod r)).Vanishes n) (n : ℕ) :
    (A.chain ℤ).Vanishes n :=
  integral_vanishing A (hQ n) fun r hr => hMod r hr (n + 1)

/-- Degree-bounded integral vanishing criterion: vanishing above degree `n` over `ℚ` and above
`n + 1` over every `ZMod r` (`r > 0`) implies integral vanishing in all degrees `≥ n`. -/
theorem integral_vanishing_above (A : FaceSystem.{u}) (n : ℕ)
    (hQ : ∀ m ≥ n, (A.chain ℚ).Vanishes m)
    (hMod : ∀ r, 0 < r → ∀ m ≥ n + 1, (A.chain (ZMod r)).Vanishes m) :
    ∀ m ≥ n, (A.chain ℤ).Vanishes m :=
  fun m hm => integral_vanishing A (hQ m hm) fun r hr => hMod r hr (m + 1) (by omega)

/-- **Supported-Subcomplex Integral Vanishing Theorem** (bridging `FaceSystem.Complex`,
`FaceSystem.Support`, and `FaceSystem.CoefficientChange`): for any face-closed support family `P`,
if `(SupportedOn P hP).complex` vanishes in degree `n` over `ℚ` and in degree `n + 1` over every
`ZMod r` (`r > 0`), then it vanishes in degree `n` over `ℤ`. -/
theorem integral_vanishing_supportedOn (A : FaceSystem.{u}) (P : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n)) (n : ℕ)
    (hQ : (SupportedOn (k := ℚ) P hP).complex.Vanishes n)
    (hMod : ∀ r, 0 < r → (SupportedOn (k := ZMod r) P hP).complex.Vanishes (n + 1)) :
    (SupportedOn (k := ℤ) P hP).complex.Vanishes n := by
  have hsubQ : ((subFaceSystem A P hP).chain ℚ).Vanishes n :=
    ((subFaceSystemToSupported A ℚ P hP).vanishes_iff
      (subFaceSystemToSupported_quasiIso A ℚ P hP n)).mpr hQ
  have hsubMod : ∀ r, 0 < r → ((subFaceSystem A P hP).chain (ZMod r)).Vanishes (n + 1) :=
    fun r hr => ((subFaceSystemToSupported A (ZMod r) P hP).vanishes_iff
      (subFaceSystemToSupported_quasiIso A (ZMod r) P hP (n + 1))).mpr (hMod r hr)
  have hsubZ : ((subFaceSystem A P hP).chain ℤ).Vanishes n :=
    integral_vanishing (subFaceSystem A P hP) hsubQ hsubMod
  exact ((subFaceSystemToSupported A ℤ P hP).vanishes_iff
    (subFaceSystemToSupported_quasiIso A ℤ P hP n)).mp hsubZ

/-- Rationalization commutes with the face-system differential. -/
theorem rationalize_comm_d (A : FaceSystem.{u}) {n : ℕ} (x : (A.chain ℤ).M (n + 1)) :
    (A.chain ℚ).d (rationalize (A.C (n + 1)) x) = rationalize (A.C n) ((A.chain ℤ).d x) :=
  changeCoefficients_comm A (Int.castRingHom ℚ) x

/-- An integral chain is a cycle iff its rationalization is a rational cycle. -/
theorem rationalize_cycle_iff (A : FaceSystem.{u}) {n : ℕ} (x : (A.chain ℤ).M n) :
    (A.chain ℚ).Cycle (rationalize (A.C n) x) ↔ (A.chain ℤ).Cycle x := by
  constructor
  · intro hx
    cases n with
    | zero => exact Cycle.degree_zero x
    | succ m =>
      rw [Cycle.iff_d_eq_zero] at hx ⊢
      apply rationalize_injective A
      rw [← rationalize_comm_d A x, hx, map_zero]
  · exact cycle_changeCoefficients A (Int.castRingHom ℚ)

end CoefficientChangeFunctor

/-- **Section 3 Bundled Package**: unifies `FaceSystem.Complex`, `FaceSystem.Support`, and
`FaceSystem.CoefficientChange` for two face-closed support families `P, Q` of a `FaceSystem A`. -/
structure FaceSystemSupportCoefficientPackage (A : FaceSystem.{u})
    (P Q : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (Q (n + 1)) (Q n)) : Prop where
  /-- Identification of `subFaceSystem A P hP` with `SupportedOn P hP` over `ℤ`. -/
  subSystem_iso_left : (subFaceSystemToSupported A ℤ P hP).QuasiIso
  /-- Identification of `subFaceSystem A Q hQ` with `SupportedOn Q hQ` over `ℤ`. -/
  subSystem_iso_right : (subFaceSystemToSupported A ℤ Q hQ).QuasiIso
  /-- Support intersection identity over `ℤ`. -/
  inter_eq : (SupportedOn (k := ℤ) P hP).inter (SupportedOn (k := ℤ) Q hQ) =
    SupportedOn (k := ℤ) (fun n => P n ∩ Q n) (face_closed_inter hP hQ)
  /-- Support union identity over `ℤ`. -/
  union_eq : (SupportedOn (k := ℤ) P hP).plus (SupportedOn (k := ℤ) Q hQ) =
    SupportedOn (k := ℤ) (fun n => P n ∪ Q n) (face_closed_union hP hQ)
  /-- Integral vanishing criterion lifted to `SupportedOn P hP`. -/
  integral_vanishing_left : ∀ n,
    (SupportedOn (k := ℚ) P hP).complex.Vanishes n →
    (∀ r, 0 < r → (SupportedOn (k := ZMod r) P hP).complex.Vanishes (n + 1)) →
    (SupportedOn (k := ℤ) P hP).complex.Vanishes n

/-- Every pair of face-closed support families `(P, Q)` on `A` satisfies
`FaceSystemSupportCoefficientPackage`. -/
theorem faceSystemSupportCoefficientPackage_mk (A : FaceSystem.{u})
    (P Q : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (Q (n + 1)) (Q n)) :
    FaceSystemSupportCoefficientPackage A P Q hP hQ where
  subSystem_iso_left := subFaceSystemToSupported_quasiIso A ℤ P hP
  subSystem_iso_right := subFaceSystemToSupported_quasiIso A ℤ Q hQ
  inter_eq := supportedOn_inter hP hQ
  union_eq := supportedOn_union hP hQ
  integral_vanishing_left := integral_vanishing_supportedOn A P hP

end FaceSystemSupportCoefficient

/-!
## Section 4: Tuple Chains & Tuple Homotopies Package
-/

section TupleChainsAndHomotopies

section TupleFunctorAndCones

universe u v₁ v₂ v₃ w

variable {k : Type u} [CommRing k]
variable {X : Type v₁} {Y : Type v₂} {Z : Type v₃}

/-- Composition law for `Tuple.push` as a chain map. -/
theorem tuple_push_compose (f : X → Y) (g : Y → Z) :
    (Tuple.push (k := k) f).compose (Tuple.push (k := k) g) = Tuple.push (k := k) (g ∘ f) :=
  Hom.ext _ _ fun _ x => Tuple.push_comp f g x

/-- A bijection `e : X ≃ Y` induces a quasi-isomorphism on tuple chain complexes. -/
theorem tuple_push_equiv_quasiIso (e : X ≃ Y) : (Tuple.push (k := k) e).QuasiIso := by
  apply Hom.quasiIso_of_bijective
  intro n
  have hL : (Tuple.push (k := k) e).compose (Tuple.push (k := k) e.symm) =
      Hom.id (Tuple.complex k X) := by
    rw [tuple_push_compose]
    have hcomp : (e.symm ∘ e : X → X) = _root_.id := funext e.symm_apply_apply
    rw [hcomp, Tuple.push_id]
  have hR : (Tuple.push (k := k) e.symm).compose (Tuple.push (k := k) e) =
      Hom.id (Tuple.complex k Y) := by
    rw [tuple_push_compose]
    have hcomp : (e ∘ e.symm : Y → Y) = _root_.id := funext e.apply_symm_apply
    rw [hcomp, Tuple.push_id]
  have hLi : LeftInverse ((Tuple.push (k := k) e.symm).f (n := n))
      ((Tuple.push (k := k) e).f (n := n)) := fun x =>
    congrArg (fun (T : (Tuple.complex k X).Hom (Tuple.complex k X)) => T.f x) hL
  have hRi : RightInverse ((Tuple.push (k := k) e.symm).f (n := n))
      ((Tuple.push (k := k) e).f (n := n)) := fun y =>
    congrArg (fun (T : (Tuple.complex k Y).Hom (Tuple.complex k Y)) => T.f y) hR
  exact ⟨hLi.injective, hRi.surjective⟩

/-- **Explicit Contracting Chain Homotopy on Tuple Chains** (bridging `TupleChains` and
`Homotopy`): any basepoint `p : X` defines a contracting homotopy `id ≃ 0` via `Tuple.cone p`. -/
def tupleConeContractingHomotopy (p : X) :
    ChainHomotopy (Hom.id (Tuple.complex k X)) Hom.zero where
  l := Tuple.cone p
  homotopy_zero x := by
    change x - 0 = (Tuple.complex k X).d (Tuple.cone p x)
    rw [sub_zero, Tuple.boundary_cone_zero]
  homotopy_succ x := by
    change x - 0 = (Tuple.complex k X).d (Tuple.cone p x) + Tuple.cone p ((Tuple.complex k X).d x)
    rw [sub_zero, Tuple.boundary_cone_succ, sub_add_cancel]

/-- Every nonempty type has an acyclic tuple chain complex in every degree. -/
theorem tuple_vanishes_of_nonempty [Nonempty X] (n : ℕ) :
    (Tuple.complex k X).Vanishes n :=
  vanishes_of_contractingHomotopy (tupleConeContractingHomotopy (Classical.arbitrary X)) n

/-- Over a field, the tuple chain complex of any nonempty type has Euler characteristic `0`. -/
theorem tuple_eulerCharacteristic_of_nonempty {K : Type u} [Field K] [Nonempty X] :
    HasEulerCharacteristic (Tuple.complex K X) 0 :=
  hasEulerCharacteristic_of_contractingHomotopy
    (tupleConeContractingHomotopy (k := K) (Classical.arbitrary X))

/-- Every chain in positive degree of `Tuple.complex k X` vanishes when `X` is empty. -/
theorem tuple_eq_zero_of_isEmpty [IsEmpty X] {n : ℕ} (x : (Tuple.complex k X).M (n + 1)) :
    x = 0 :=
  Finsupp.ext fun a => isEmptyElim (a 0)

/-- The tuple chain complex of an empty type has rank-one homology concentrated in degree `0`. -/
theorem tuple_rankOneAt_of_isEmpty [IsEmpty X] :
    RankOneAt (Tuple.complex k X) 0 := by
  refine ⟨?_, ?_⟩
  · rintro (_ | m) hm
    · exact False.elim (hm rfl)
    · intro x _
      rw [tuple_eq_zero_of_isEmpty x]
      exact IsBoundary.zero
  · let b := (Tuple.complex k X).boundary 0
    have hb : b = ⊥ := eq_bot_iff.mpr fun x hx => by
      rcases (show (Tuple.complex k X).IsBoundary x.val from hx) with ⟨y, hy⟩
      apply (Submodule.mem_bot k).mpr
      apply Subtype.ext
      rw [← hy, tuple_eq_zero_of_isEmpty y, map_zero]
      rfl
    exact ⟨(b.quotEquivOfEqBot hb).trans
      ((show (Tuple.complex k X).Z 0 ≃ₗ[k] (Tuple.complex k X).M 0 from Submodule.topEquiv).trans
        (Finsupp.uniqueLinearEquiv k (α := Fin 0 → X) k (default : Fin 0 → X)))⟩

/-- Over a field, the tuple chain complex of an empty type has Euler characteristic `1`. -/
theorem tuple_eulerCharacteristic_of_isEmpty {K : Type u} [Field K] [IsEmpty X] :
    HasEulerCharacteristic (Tuple.complex K X) 1 := by
  simpa using hasEulerCharacteristic_of_rankOneAt (tuple_rankOneAt_of_isEmpty (k := K) (X := X))

/-- Set of `n`-tuples in `X` all of whose vertices lie in a subset `S ⊆ X`. -/
def tupleCellsIn (S : Set X) (n : ℕ) : Set (Fin n → X) :=
  {a | ∀ i, a i ∈ S}

/-- `tupleCellsIn S` is closed under all tuple face operators `deleteCoord i`. -/
theorem tupleCellsIn_face_closed (S : Set X) :
    ∀ n (i : Fin (n + 1)),
      MapsTo ((Tuple X).face i) (tupleCellsIn S (n + 1)) (tupleCellsIn S n) :=
  fun _ i _ ha j => ha (i.succAbove j)

/-- The subcomplex of `Tuple.complex k X` spanned by tuples with all vertices in `S ⊆ X`. -/
def tupleSupportedIn (k : Type u) [CommRing k] (S : Set X) :
    Subcomplex (Tuple.complex k X) :=
  SupportedOn (A := Tuple X) (k := k) (tupleCellsIn S) (tupleCellsIn_face_closed S)

/-- Monotonicity of `tupleSupportedIn` in the vertex subset `S`. -/
theorem tupleSupportedIn_mono {S T : Set X} (hST : S ⊆ T) :
    ContainedIn (tupleSupportedIn k S) (tupleSupportedIn k T) :=
  supportedOn_mono (tupleCellsIn_face_closed S) (tupleCellsIn_face_closed T)
    fun _ _ ha i => hST (ha i)

/-- `tupleSupportedIn` sends intersections of vertex sets to subcomplex intersections. -/
theorem tupleSupportedIn_inter (S T : Set X) :
    (tupleSupportedIn k S).inter (tupleSupportedIn k T) = tupleSupportedIn k (S ∩ T) := by
  rw [tupleSupportedIn, tupleSupportedIn, supportedOn_inter]
  apply Subcomplex.ext
  intro n
  have hset : tupleCellsIn S n ∩ tupleCellsIn T n = tupleCellsIn (S ∩ T) n := by
    ext a
    exact ⟨fun ⟨hS, hT⟩ i => ⟨hS i, hT i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  change carrier (A := Tuple X) (k := k) (tupleCellsIn S n ∩ tupleCellsIn T n) =
    carrier (A := Tuple X) (k := k) (tupleCellsIn (S ∩ T) n)
  rw [hset]

/-- `Tuple.cone p` preserves `tupleSupportedIn k S` whenever `p ∈ S`. -/
theorem tuple_cone_preserves_supportedIn {S : Set X} {p : X} (hp : p ∈ S) (n : ℕ) :
    @(tupleSupportedIn k S).S n ≤
      (@(tupleSupportedIn k S).S (n + 1)).comap (Tuple.cone (k := k) p) := by
  refine FaceSystem.maps_support (tupleCellsIn S n) (Tuple.cone p)
    (carrier (tupleCellsIn S (n + 1))) fun a ha => ?_
  rw [Tuple.cone_on]
  exact FaceSystem.basis_mem_support (A := Tuple X) (k := k) (tupleCellsIn S (n + 1))
    (show Fin.cons p a ∈ tupleCellsIn S (n + 1) from fun j => Fin.cases hp (fun i => ha i) j)

/-- For any nonempty subset `S ⊆ X`, `(tupleSupportedIn k S).complex` is contractible, hence
acyclic in every degree. -/
theorem tupleSupportedIn_vanishes_of_nonempty {S : Set X} (hS : S.Nonempty) (n : ℕ) :
    (tupleSupportedIn k S).complex.Vanishes n := by
  obtain ⟨p, hp⟩ := hS
  have H : ChainHomotopy (Hom.id (tupleSupportedIn k S).complex) Hom.zero := by
    have hZ : MapsInto (tupleSupportedIn k S) (tupleSupportedIn k S) Hom.zero :=
      fun _ _ _ => (tupleSupportedIn k S).S.zero_mem
    have hR := (tupleConeContractingHomotopy (k := k) p).restrictHomotopy
      (T := tupleSupportedIn k S) (U := tupleSupportedIn k S)
      (fun _ => le_rfl) hZ
      (fun m => tuple_cone_preserves_supportedIn hp m)
    have hId : subcomplexMap (T := tupleSupportedIn k S) (U := tupleSupportedIn k S)
        (f := Hom.id (Tuple.complex k X)) (fun _ => le_rfl) =
        Hom.id (tupleSupportedIn k S).complex := subcomplexMap_ident
    have hZero : subcomplexMap (T := tupleSupportedIn k S) (U := tupleSupportedIn k S)
        (f := Hom.zero) hZ = Hom.zero :=
      Hom.ext _ _ fun _ _ => rfl
    rwa [hId, hZero] at hR
  exact vanishes_of_contractingHomotopy H n

/-- Coefficient change commutes with `Tuple.cone p`. -/
theorem tuple_changeCoefficients_cone {K : Type w} [CommRing K]
    (φ : k →+* K) (p : X) (n : ℕ) (x : (Tuple.complex k X).M n) :
    changeCoefficients (Tuple X) φ (n + 1) (Tuple.cone p x) =
      Tuple.cone p (changeCoefficients (Tuple X) φ n x) := by
  let lhs : (Tuple.complex k X).M n →ₛₗ[φ] (Tuple.complex K X).M (n + 1) :=
    (changeCoefficients (Tuple X) φ (n + 1)).comp (Tuple.cone p)
  let rhs : (Tuple.complex k X).M n →ₛₗ[φ] (Tuple.complex K X).M (n + 1) :=
    (Tuple.cone p).comp (changeCoefficients (Tuple X) φ n)
  suffices h : lhs = rhs from DFunLike.congr_fun h x
  apply Finsupp.lhom_ext
  intro a r
  have h1 : Finsupp.single a r = r • (Tuple.generator a : (Tuple.complex k X).M n) := by
    rw [Tuple.generator, basisVector, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smulₛₗ, map_smulₛₗ]
  congr 1
  change changeCoefficients (Tuple X) φ (n + 1) (Tuple.cone p (Tuple.generator a)) =
    Tuple.cone p (changeCoefficients (Tuple X) φ n (Tuple.generator a))
  rw [Tuple.cone_on, changeCoefficients_basis, changeCoefficients_basis, Tuple.cone_on]

/-- Coefficient change commutes with `Tuple.push f`. -/
theorem tuple_changeCoefficients_push {K : Type w} [CommRing K]
    (φ : k →+* K) (f : X → Y) (n : ℕ) (x : (Tuple.complex k X).M n) :
    changeCoefficients (Tuple Y) φ n ((Tuple.push f).f x) =
      (Tuple.push f).f (changeCoefficients (Tuple X) φ n x) := by
  let lhs : (Tuple.complex k X).M n →ₛₗ[φ] (Tuple.complex K Y).M n :=
    (changeCoefficients (Tuple Y) φ n).comp (Tuple.push f).f
  let rhs : (Tuple.complex k X).M n →ₛₗ[φ] (Tuple.complex K Y).M n :=
    (Tuple.push f).f.comp (changeCoefficients (Tuple X) φ n)
  suffices h : lhs = rhs from DFunLike.congr_fun h x
  apply Finsupp.lhom_ext
  intro a r
  have h1 : Finsupp.single a r = r • (Tuple.generator a : (Tuple.complex k X).M n) := by
    rw [Tuple.generator, basisVector, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smulₛₗ, map_smulₛₗ]
  congr 1
  change changeCoefficients (Tuple Y) φ n ((Tuple.push f).f (Tuple.generator a)) =
    (Tuple.push f).f (changeCoefficients (Tuple X) φ n (Tuple.generator a))
  rw [Tuple.push_axis, changeCoefficients_basis, changeCoefficients_basis, Tuple.push_axis]

end TupleFunctorAndCones

section TupleFillHomotopies

universe u v₁ v₂ v₃ v₄ w

variable {k : Type u} [CommRing k]
variable {X : Type v₁} {Y : Type v₂} {X' : Type v₃} {Y' : Type v₄}

/-- Any two chain maps `f, g : Tuple.complex k X → Tuple.complex k Y` agreeing in degree `0`
induce equal maps on homology in every degree, given any fill selector `s`. -/
theorem tupleFill_homologous (f g : (Tuple.complex k X).Hom (Tuple.complex k Y))
    (s : ∀ n, (Fin (n + 1) → X) → Y) (P : f.f (n := 0) = g.f) (n : ℕ) :
    f.homologyMap n = g.homologyMap n :=
  (Tuple.Fill.chainHomotopy f g s P).homologous

/-- If `Y` is nonempty, any two chain maps `Tuple.complex k X → Tuple.complex k Y` agreeing in
degree `0` are chain-homotopic via a constant fill selector. -/
def tupleFillChainHomotopyOfNonempty [Nonempty Y]
    (f g : (Tuple.complex k X).Hom (Tuple.complex k Y)) (P : f.f (n := 0) = g.f) :
    ChainHomotopy f g :=
  Tuple.Fill.chainHomotopy f g (fun _ _ => Classical.arbitrary Y) P

/-- Any two functions `f, g : X → Y` induce equal maps in degree `0` on `Tuple.complex k`. -/
theorem tuple_push_eq_degree_zero (f g : X → Y) :
    (Tuple.push (k := k) f).f (n := 0) = (Tuple.push (k := k) g).f := by
  apply Tuple.ext_tupleMap
  intro a
  rw [Tuple.push_axis, Tuple.push_axis]
  congr 1
  funext i
  exact Fin.elim0 i

/-- Any two functions `f, g : X → Y` into a nonempty type `Y` induce chain-homotopic maps
`Tuple.push f` and `Tuple.push g`, hence identical maps on homology. -/
def tuplePushChainHomotopy [Nonempty Y] (f g : X → Y) :
    ChainHomotopy (Tuple.push (k := k) f) (Tuple.push (k := k) g) :=
  tupleFillChainHomotopyOfNonempty (Tuple.push f) (Tuple.push g)
    (tuple_push_eq_degree_zero f g)

/-- **Hereditary Support Preservation for `Tuple.Fill`** (bridging `FaceSystem.Support`,
`TupleChains`, `TupleHomotopy`, and `Homotopy`): if `f, g` map `tupleSupportedIn k S` into
`tupleSupportedIn k T` and the fill selector `s` picks vertices in `T` on tuples in `S`, then
`Fill.chainHomotopy f g s P` preserves `(tupleSupportedIn k S, tupleSupportedIn k T)`. -/
theorem tupleFill_preserves_supportedIn
    (f g : (Tuple.complex k X).Hom (Tuple.complex k Y))
    (s : ∀ n, (Fin (n + 1) → X) → Y) (P : f.f (n := 0) = g.f)
    {S : Set X} {T : Set Y}
    (hf : MapsInto (tupleSupportedIn k S) (tupleSupportedIn k T) f)
    (hg : MapsInto (tupleSupportedIn k S) (tupleSupportedIn k T) g)
    (hs : ∀ n (a : Fin (n + 1) → X), a ∈ tupleCellsIn S (n + 1) → s n a ∈ T) :
    (Tuple.Fill.chainHomotopy f g s P).PreservesSubcomplex
      (tupleSupportedIn k S) (tupleSupportedIn k T) := by
  intro n
  induction n with
  | zero =>
    intro x _
    change Tuple.Fill.homotopyOperator f g s 0 x ∈ (tupleSupportedIn k T).S
    rw [Tuple.Fill.homotopyOperator, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | succ m ih =>
    refine FaceSystem.maps_support (tupleCellsIn S (m + 1))
      (Tuple.Fill.homotopyOperator f g s (m + 1))
      (carrier (tupleCellsIn T (m + 2))) fun a ha => ?_
    rw [Tuple.Fill.homotopy_generator]
    apply tuple_cone_preserves_supportedIn (hs m a ha) (m + 1)
    have haS : (Tuple.generator a : (Tuple.complex k X).M (m + 1)) ∈ (tupleSupportedIn k S).S :=
      FaceSystem.basis_mem_support (A := Tuple X) (k := k) (tupleCellsIn S (m + 1)) ha
    have hfa : f.f (Tuple.generator a) ∈ (tupleSupportedIn k T).S := hf (m + 1) haS
    have hga : g.f (Tuple.generator a) ∈ (tupleSupportedIn k T).S := hg (m + 1) haS
    have hda : (Tuple.complex k X).d (Tuple.generator a) ∈ (tupleSupportedIn k S).S :=
      (tupleSupportedIn k S).d_mem haS
    have hha : Tuple.Fill.homotopyOperator f g s m ((Tuple.complex k X).d (Tuple.generator a)) ∈
        (tupleSupportedIn k T).S := ih hda
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hfa hga) hha

/-- Hereditary fill homotopies descend to equal maps on subcomplex and relative homology for
vertex-set support subcomplexes. -/
theorem tupleFill_relative_homologous
    (f g : (Tuple.complex k X).Hom (Tuple.complex k Y))
    (s : ∀ n, (Fin (n + 1) → X) → Y) (P : f.f (n := 0) = g.f)
    {S : Set X} {T : Set Y}
    (hf : MapsInto (tupleSupportedIn k S) (tupleSupportedIn k T) f)
    (hg : MapsInto (tupleSupportedIn k S) (tupleSupportedIn k T) g)
    (hs : ∀ n (a : Fin (n + 1) → X), a ∈ tupleCellsIn S (n + 1) → s n a ∈ T) (n : ℕ) :
    (subcomplexMap hf).homologyMap n = (subcomplexMap hg).homologyMap n ∧
      (relativeMap hf).homologyMap n = (relativeMap hg).homologyMap n :=
  have hP := tupleFill_preserves_supportedIn f g s P hf hg hs
  ⟨chainHomotopy_restrict_homologous (Tuple.Fill.chainHomotopy f g s P) hf hg hP n,
   chainHomotopy_quotient_homologous (Tuple.Fill.chainHomotopy f g s P) hf hg hP n⟩

/-- Naturality of `Fill.chainHomotopy` expressed as equality of pre- and post-composed homotopy
operators under `(p, q)`. -/
theorem tupleFill_natural_homotopy
    (f g : (Tuple.complex k X).Hom (Tuple.complex k Y))
    (s : ∀ n, (Fin (n + 1) → X) → Y)
    (F G : (Tuple.complex k X').Hom (Tuple.complex k Y'))
    (t : ∀ n, (Fin (n + 1) → X') → Y')
    (p : X → X') (q : Y → Y')
    (hW : ∀ n a, t n (p ∘ a) = q (s n a))
    (ha : f.compose (Tuple.push q) = (Tuple.push p).compose F)
    (hb : g.compose (Tuple.push q) = (Tuple.push p).compose G)
    (n : ℕ) :
    (Tuple.push q).f ∘ₗ Tuple.Fill.homotopyOperator f g s n =
      Tuple.Fill.homotopyOperator F G t n ∘ₗ (Tuple.push p).f :=
  LinearMap.ext fun x => Tuple.Fill.homotopy_natural f g s F G t p q hW ha hb x

/-- **Degree-Zero Homotopy Equivalence Criterion on Tuple Chains**:
if `f : Tuple X → Tuple Y` and `g : Tuple Y → Tuple X` are inverse in degree `0` and both `X` and
`Y` are nonempty, then `(f, g)` upgrades to a full `ChainHomotopyEquiv`. -/
def tupleChainHomotopyEquivOfDegreeZero [Nonempty X] [Nonempty Y]
    (f : (Tuple.complex k X).Hom (Tuple.complex k Y))
    (g : (Tuple.complex k Y).Hom (Tuple.complex k X))
    (hL : (f.compose g).f (n := 0) = (Hom.id (Tuple.complex k X)).f)
    (hR : (g.compose f).f (n := 0) = (Hom.id (Tuple.complex k Y)).f) :
    ChainHomotopyEquiv (Tuple.complex k X) (Tuple.complex k Y) where
  toFun := f
  invFun := g
  leftInv := tupleFillChainHomotopyOfNonempty (f.compose g) (Hom.id _) hL
  rightInv := tupleFillChainHomotopyOfNonempty (g.compose f) (Hom.id _) hR

/-- **Coefficient-Change Compatibility of `Tuple.Fill.homotopyOperator`** (bridging
`CoefficientChange`, `TupleChains`, and `TupleHomotopy`): if `f, g` commute with
`changeCoefficients` along `φ : k →+* K`, then so does `Fill.homotopyOperator`. -/
theorem tupleFill_changeCoefficients {K : Type w} [CommRing K] (φ : k →+* K)
    (f g : (Tuple.complex k X).Hom (Tuple.complex k Y))
    (F G : (Tuple.complex K X).Hom (Tuple.complex K Y))
    (s : ∀ n, (Fin (n + 1) → X) → Y)
    (hf : ∀ n (x : (Tuple.complex k X).M n),
      changeCoefficients (Tuple Y) φ n (f.f x) = F.f (changeCoefficients (Tuple X) φ n x))
    (hg : ∀ n (x : (Tuple.complex k X).M n),
      changeCoefficients (Tuple Y) φ n (g.f x) = G.f (changeCoefficients (Tuple X) φ n x))
    (n : ℕ) (x : (Tuple.complex k X).M n) :
    changeCoefficients (Tuple Y) φ (n + 1) (Tuple.Fill.homotopyOperator f g s n x) =
      Tuple.Fill.homotopyOperator F G s n (changeCoefficients (Tuple X) φ n x) := by
  induction n with
  | zero =>
    rw [Tuple.Fill.homotopyOperator, Tuple.Fill.homotopyOperator, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]
  | succ m ih =>
    let lhs : (Tuple.complex k X).M (m + 1) →ₛₗ[φ] (Tuple.complex K Y).M (m + 2) :=
      (changeCoefficients (Tuple Y) φ (m + 2)).comp (Tuple.Fill.homotopyOperator f g s (m + 1))
    let rhs : (Tuple.complex k X).M (m + 1) →ₛₗ[φ] (Tuple.complex K Y).M (m + 2) :=
      (Tuple.Fill.homotopyOperator F G s (m + 1)).comp (changeCoefficients (Tuple X) φ (m + 1))
    suffices h : lhs = rhs from DFunLike.congr_fun h x
    apply Finsupp.lhom_ext
    intro a r
    have h1 : Finsupp.single a r = r • (Tuple.generator a : (Tuple.complex k X).M (m + 1)) := by
      rw [Tuple.generator, basisVector, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smulₛₗ, map_smulₛₗ]
    congr 1
    change changeCoefficients (Tuple Y) φ (m + 2)
        (Tuple.Fill.homotopyOperator f g s (m + 1) (Tuple.generator a)) =
      Tuple.Fill.homotopyOperator F G s (m + 1)
        (changeCoefficients (Tuple X) φ (m + 1) (Tuple.generator a))
    rw [Tuple.Fill.homotopy_generator, tuple_changeCoefficients_cone, changeCoefficients_basis,
      Tuple.Fill.homotopy_generator]
    congr 1
    rw [map_sub, map_sub, hf, hg, ih, ← changeCoefficients_comm, changeCoefficients_basis]

end TupleFillHomotopies

/-- **Section 4 Bundled Package**: unifies `FaceSystem.TupleChains` and `FaceSystem.TupleHomotopy`
with contracting cone homotopies, vertex-set support subcomplexes, and natural fill homotopies. -/
structure TupleChainsHomotopyPackage (k : Type u) [CommRing k] (X : Type v₁) (Y : Type v₂)
    [Nonempty X] [Nonempty Y] : Prop where
  /-- Acyclicity of `Tuple.complex k X`. -/
  vanishes_src : ∀ n, (Tuple.complex k X).Vanishes n
  /-- Acyclicity of `Tuple.complex k Y`. -/
  vanishes_dst : ∀ n, (Tuple.complex k Y).Vanishes n
  /-- Any two maps `f, g : X → Y` induce equal homology maps on tuple chains. -/
  push_homologous : ∀ (f g : X → Y) (n : ℕ),
    (Tuple.push (k := k) f).homologyMap n = (Tuple.push (k := k) g).homologyMap n
  /-- Any two chain maps agreeing in degree `0` induce equal homology maps. -/
  fill_homologous : ∀ (f g : (Tuple.complex k X).Hom (Tuple.complex k Y)),
    f.f (n := 0) = g.f → ∀ n, f.homologyMap n = g.homologyMap n
  /-- Every nonempty subset `S ⊆ X` has an acyclic vertex-support subcomplex. -/
  supported_vanishes : ∀ (S : Set X), S.Nonempty → ∀ n, (tupleSupportedIn k S).complex.Vanishes n

/-- Every pair of nonempty types `(X, Y)` satisfies `TupleChainsHomotopyPackage k X Y`. -/
theorem tupleChainsHomotopyPackage_mk (k : Type u) [CommRing k] (X : Type v₁) (Y : Type v₂)
    [Nonempty X] [Nonempty Y] : TupleChainsHomotopyPackage k X Y where
  vanishes_src := tuple_vanishes_of_nonempty
  vanishes_dst := tuple_vanishes_of_nonempty
  push_homologous f g _ := (tuplePushChainHomotopy f g).homologous
  fill_homologous f g hP _ := (tupleFillChainHomotopyOfNonempty f g hP).homologous
  supported_vanishes _ hS := tupleSupportedIn_vanishes_of_nonempty hS

end TupleChainsAndHomotopies

/-!
## Section 5: Master Augmented-Complex & Face-System Unifying Assembly
-/

section MasterAssembly

universe u v

/-- **Master Unifying Theorem 1 — Face-System Mayer–Vietoris, Euler & Concentration**:
unifies `FaceSystem.Complex`, `FaceSystem.Support`, `Subcomplex`, `ExactSequence`, `DirectSum`,
`EulerCharacteristic`, and `ConcentratedHomology` for two face-closed support families `(P, Q)`
over a field `K`. -/
theorem faceSystem_mayerVietoris_euler_and_concentration
    {K : Type u} [Field K] (A : FaceSystem.{v})
    (P Q : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (Q (n + 1)) (Q n))
    {n : ℕ}
    (hPA : ∀ i, (SupportedOn (k := K) P hP).complex.Vanishes i)
    (hQA : ∀ i, (SupportedOn (k := K) Q hQ).complex.Vanishes i)
    (hPQ : RankOneAt
      (SupportedOn (k := K) (fun m => P m ∩ Q m) (face_closed_inter hP hQ)).complex n) :
    RankOneAt
        (SupportedOn (k := K) (fun m => P m ∪ Q m) (face_closed_union hP hQ)).complex (n + 1) ∧
      HasEulerCharacteristic
        (SupportedOn (k := K) (fun m => P m ∪ Q m) (face_closed_union hP hQ)).complex
        ((-1 : ℤ) ^ (n + 1)) := by
  have hRank : RankOneAt
      (SupportedOn (k := K) (fun m => P m ∪ Q m) (face_closed_union hP hQ)).complex (n + 1) := by
    rw [← supportedOn_union hP hQ]
    rw [← supportedOn_inter hP hQ] at hPQ
    exact rankOneAt_mayerVietoris_shift (SupportedOn (k := K) P hP) (SupportedOn (k := K) Q hQ)
      hPQ hPA hQA
  exact ⟨hRank, hasEulerCharacteristic_of_rankOneAt hRank⟩

/-- **Master Unifying Theorem 2 — Small-Chain Homotopy Approximation, Excision & Integral
Vanishing**: unifies `Homotopy`, `SmallChains`, `FaceSystem.Support`, `CoefficientChange`,
and `EulerCharacteristic` for nested face-closed supports `P ⊆ Q`. -/
theorem faceSystem_smallChain_euler_and_integral_vanishing
    (A : FaceSystem.{v}) (P Q : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (Q (n + 1)) (Q n))
    (hPQ : ∀ n, P n ⊆ Q n)
    (wQ : Approximates (SupportedOn (k := ℚ) P hP) (SupportedOn (k := ℚ) Q hQ))
    (wMod : ∀ r, 0 < r →
      Approximates (SupportedOn (k := ZMod r) P hP) (SupportedOn (k := ZMod r) Q hQ))
    {n : ℕ}
    (hVanQ : (SupportedOn (k := ℚ) P hP).complex.Vanishes n)
    (hVanMod : ∀ r, 0 < r → (SupportedOn (k := ZMod r) P hP).complex.Vanishes (n + 1)) :
    (SupportedOn (k := ℤ) Q hQ).complex.Vanishes n ∧
      (∀ d : ℤ, HasEulerCharacteristic (SupportedOn (k := ℚ) P hP).complex d ↔
        HasEulerCharacteristic (SupportedOn (k := ℚ) Q hQ).complex d) := by
  have hQ_Q : (SupportedOn (k := ℚ) Q hQ).complex.Vanishes n :=
    ((inclusionMap wQ.le).vanishes_iff (wQ.quasiIso n)).mp hVanQ
  have hQ_Mod : ∀ r, 0 < r → (SupportedOn (k := ZMod r) Q hQ).complex.Vanishes (n + 1) := by
    intro r hr
    exact ((inclusionMap (wMod r hr).le).vanishes_iff ((wMod r hr).quasiIso (n + 1))).mp
      (hVanMod r hr)
  have _ := hPQ
  exact ⟨integral_vanishing_supportedOn A Q hQ n hQ_Q hQ_Mod,
    fun d => hasEulerCharacteristic_iff_of_approximates wQ d⟩

/-- **Master Unifying Theorem 3 — Complete Homological Characterization of Tuple Chains**:
combines `TupleChains`, `TupleHomotopy`, `Homotopy`, `Support`, `CoefficientChange`,
`EulerCharacteristic`, and `ConcentratedHomology` for nonempty and empty vertex types. -/
theorem tuple_full_homological_characterization (K : Type u) [Field K]
    (X : Type v) (E : Type v) [Nonempty X] [IsEmpty E] :
    (∀ n, (Tuple.complex ℤ X).Vanishes n) ∧
      HasEulerCharacteristic (Tuple.complex K X) 0 ∧
      RankOneAt (Tuple.complex K E) 0 ∧
      HasEulerCharacteristic (Tuple.complex K E) 1 :=
  ⟨integral_vanishing_all (Tuple X)
      (fun _ => tuple_vanishes_of_nonempty _)
      (fun _ _ _ => tuple_vanishes_of_nonempty _),
    tuple_eulerCharacteristic_of_nonempty,
    tuple_rankOneAt_of_isEmpty,
    tuple_eulerCharacteristic_of_isEmpty⟩

/-- **Master Unifying Package**: bundles all four section packages into a single coherent
structure bridging all thirteen leaf modules of `AugmentedComplex/` and `FaceSystem/`. -/
structure AugmentedComplexFaceSystemMasterPackage
    (K : Type u) [Field K] (A : FaceSystem.{v})
    (P Q : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (Q (n + 1)) (Q n))
    (X Y : Type v) [Nonempty X] [Nonempty Y] (n : ℕ) : Prop where
  /-- Section 1 package on `(SupportedOn P hP, SupportedOn Q hQ)` over `K`. -/
  section1 : AugmentedComplexExactDirectSumPackage
    (SupportedOn (k := K) P hP) (SupportedOn (k := K) Q hQ)
  /-- Section 2 package on `Approximates (SupportedOn P hP) (SupportedOn P hP)`. -/
  section2 : HomotopySmallChainsEulerConcentrationPackage
    (SupportedOn (k := K) P hP) (SupportedOn (k := K) P hP) n
  /-- Section 3 package on `(A, P, Q)`. -/
  section3 : FaceSystemSupportCoefficientPackage A P Q hP hQ
  /-- Section 4 package on `(K, X, Y)`. -/
  section4 : TupleChainsHomotopyPackage K X Y

/-- Master constructor instantiating `AugmentedComplexFaceSystemMasterPackage`. -/
theorem augmentedComplexFaceSystemMasterPackage_mk
    (K : Type u) [Field K] (A : FaceSystem.{v})
    (P Q : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n))
    (hQ : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (Q (n + 1)) (Q n))
    (X Y : Type v) [Nonempty X] [Nonempty Y] (n : ℕ) :
    AugmentedComplexFaceSystemMasterPackage K A P Q hP hQ X Y n where
  section1 := augmentedComplexExactDirectSumPackage_mk
    (SupportedOn (k := K) P hP) (SupportedOn (k := K) Q hQ)
  section2 := homotopySmallChainsEulerConcentrationPackage_of_approximates
    (approximates_refl (SupportedOn (k := K) P hP)) n
  section3 := faceSystemSupportCoefficientPackage_mk A P Q hP hQ
  section4 := tupleChainsHomotopyPackage_mk K X Y

/-- **Master Ten-Pillar Axiom Verification Structure**: certifies every core homological pillar
across all thirteen leaf modules (`Basic`, `Subcomplex`, `ExactSequence`, `DirectSum`, `Homotopy`,
`SmallChains`, `EulerCharacteristic`, `ConcentratedHomology`, `FaceSystem.Complex`,
`FaceSystem.Support`, `FaceSystem.CoefficientChange`, `FaceSystem.TupleChains`, and
`FaceSystem.TupleHomotopy`). -/
structure AugmentedComplexFaceSystemAxiomVerification (K : Type) [Field K] : Prop where
  /-- Pillar 1 (`Basic` + `ExactSequence`): five-lemma in the middle direction. -/
  five_lemma_middle : ∀ {A B C D E F : AugmentedComplex.{0, 0} K}
    {f : A.Hom B} {g : B.Hom C} {f' : D.Hom E} {g' : E.Hom F}
    {p : A.Hom D} {q : B.Hom E} {r : C.Hom F},
    ShortExact f g → ShortExact f' g' →
    p.compose f' = f.compose q → q.compose g' = g.compose r →
    p.QuasiIso → r.QuasiIso → q.QuasiIso
  /-- Pillar 2 (`Subcomplex` + `ExactSequence`): inclusion quasi-iso iff quotient acyclic. -/
  subcomplex_acyclic_criterion : ∀ {A : AugmentedComplex.{0, 0} K} (T : A.Subcomplex),
    T.inclusion.QuasiIso ↔ ∀ n, T.quotientComplex.Vanishes n
  /-- Pillar 3 (`DirectSum` + `Subcomplex`): algebraic excision `T / (T ∩ L) ≃ (T + L) / L`. -/
  subcomplex_excision : ∀ {A : AugmentedComplex.{0, 0} K} (T L : A.Subcomplex),
    (subcomplexExcisionMap T L).QuasiIso
  /-- Pillar 4 (`Homotopy`): chain homotopy equivalence implies quasi-isomorphism. -/
  homotopy_equiv_quasiIso : ∀ {A B : AugmentedComplex.{0, 0} K} (e : ChainHomotopyEquiv A B),
    e.toFun.QuasiIso
  /-- Pillar 5 (`SmallChains` + `Subcomplex`): `Approximates` induces inclusion & quotient
  quasi-isomorphisms. -/
  smallChains_quasiIso : ∀ {A : AugmentedComplex.{0, 0} K} {T U : A.Subcomplex}
    (w : Approximates T U), (inclusionMap w.le).QuasiIso ∧ (relativeInclusion w.le).QuasiIso
  /-- Pillar 6 (`EulerCharacteristic` + `ConcentratedHomology`): `RankOneAt A n` implies
  `HasEulerCharacteristic A ((-1)^n)`. -/
  rankOne_euler : ∀ {A : AugmentedComplex.{0, 0} K} {n : ℕ},
    RankOneAt A n → HasEulerCharacteristic A ((-1 : ℤ) ^ n)
  /-- Pillar 7 (`EulerCharacteristic` + `DirectSum` + `Subcomplex`): Mayer–Vietoris
  inclusion–exclusion Euler characteristic formula. -/
  mayerVietoris_euler : ∀ {A : AugmentedComplex.{0, 0} K} {d e c : ℤ} (T L : A.Subcomplex),
    HasEulerCharacteristic T.complex d → HasEulerCharacteristic L.complex e →
    HasEulerCharacteristic (T.inter L).complex c →
    HasEulerCharacteristic (T.plus L).complex (d + e - c)
  /-- Pillar 8 (`FaceSystem.Complex` + `FaceSystem.Support`): sub-face-system agrees with
  `SupportedOn` up to quasi-isomorphism. -/
  faceSystem_support_iso : ∀ (A : FaceSystem.{0}) (P : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n)),
    (subFaceSystemToSupported A K P hP).QuasiIso
  /-- Pillar 9 (`FaceSystem.CoefficientChange` + `FaceSystem.Support`): integral vanishing of
  face-closed support subcomplexes from rational and modular vanishing. -/
  faceSystem_integral_vanishing : ∀ (A : FaceSystem.{0}) (P : ∀ n, Set (A.C n))
    (hP : ∀ n (i : Fin (n + 1)), MapsTo (A.face i) (P (n + 1)) (P n)) (n : ℕ),
    (SupportedOn (k := ℚ) P hP).complex.Vanishes n →
    (∀ r, 0 < r → (SupportedOn (k := ZMod r) P hP).complex.Vanishes (n + 1)) →
    (SupportedOn (k := ℤ) P hP).complex.Vanishes n
  /-- Pillar 10 (`FaceSystem.TupleChains` + `FaceSystem.TupleHomotopy`): nonempty tuple complexes
  are acyclic with Euler characteristic `0`, and degree-zero agreement yields homology equality. -/
  tuple_contractible_and_fill : ∀ {X Y : Type} [Nonempty X] [Nonempty Y]
    (f g : (Tuple.complex K X).Hom (Tuple.complex K Y)),
    f.f (n := 0) = g.f →
    HasEulerCharacteristic (Tuple.complex K X) 0 ∧ ∀ n, f.homologyMap n = g.homologyMap n

/-- **Master Verification Theorem**: every field `K` satisfies all ten pillars of
`AugmentedComplexFaceSystemAxiomVerification K`. -/
theorem augmentedComplexFaceSystemAxiomVerification_holds (K : Type) [Field K] :
    AugmentedComplexFaceSystemAxiomVerification K where
  five_lemma_middle S L ha hb hP hR := shortExact_quasiIso_of_ladder_middle S L ha hb hP hR
  subcomplex_acyclic_criterion T := inclusion_quasiIso_iff_quotient_acyclic T
  subcomplex_excision T L := subcomplexExcisionMap_quasiIso T L
  homotopy_equiv_quasiIso e := e.quasiIso_toFun
  smallChains_quasiIso w := ⟨w.quasiIso, approximates_relativeInclusion_quasiIso w⟩
  rankOne_euler h := hasEulerCharacteristic_of_rankOneAt h
  mayerVietoris_euler T L hT hL hI := hasEulerCharacteristic_mayerVietoris_union T L hT hL hI
  faceSystem_support_iso A P hP := subFaceSystemToSupported_quasiIso A K P hP
  faceSystem_integral_vanishing A P hP n hQ hM := integral_vanishing_supportedOn A P hP n hQ hM
  tuple_contractible_and_fill f g h0 :=
    ⟨tuple_eulerCharacteristic_of_nonempty,
     fun _ => (tupleFillChainHomotopyOfNonempty f g h0).homologous⟩

end MasterAssembly

end ExoticS4.Paper.HomotopySphere.AugmentedComplexFaceSystemAssembly
