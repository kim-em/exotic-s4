module

public import ExoticS4.Lib.Homological.DGCat.ChangeOfRings
public import ExoticS4.Lib.Homological.DGCat.DerivedChangeOfRings
public import ExoticS4.Lib.Homological.DGCat.DerivedCapTensor
public import ExoticS4.Lib.Homological.DGCat.CommonDiagonal
public import ExoticS4.Lib.Homological.DGCat.ConeExchange
public import ExoticS4.Lib.Homological.DGCat.ConeOctahedron
public import ExoticS4.Lib.Homological.DGCat.WidthCounit
public import ExoticS4.Lib.Homological.DGCat.WidthDiagonal
public import ExoticS4.Lib.Homological.DGCat.WidthCapMap
public import ExoticS4.Lib.Homological.DGCat.WidthPairing
public import ExoticS4.Lib.Homological.DGCat.WidthKanSewing
public import ExoticS4.Lib.Homological.DGCat.WidthQuotientDiagonal
public import ExoticS4.Lib.Homological.DGCat.WidthLocalizing
public import ExoticS4.Lib.Homological.DGCat.WidthProductBar
public import ExoticS4.Lib.Homological.DGCat.ChangeOfSewing

/-!
# Width Kan sewing, derived change of rings, cone octahedra, and localizing criteria

This pure-library assembly unifies fifteen `ExoticS4.Lib.Homological.DGCat` leaves covering
derived change of rings, derived cap-tensor pairings, cone exchange and octahedral equivalences,
common diagonal strictness comparisons, width counit/diagonal/cap-map/pairing duality, Kan sewing
over dg quotients, Drinfeld's localizing module criterion, product-bar local nilpotence, and
arbitrary-cap change of sewing:

1. **Section 1 — Change of Rings, Derived Change of Rings & Derived Cap-Tensor Package**
   (`ChangeOfRings`, `DerivedChangeOfRings`, `DerivedCapTensor`): bigraded cohomology equivalences,
   acyclicity and `CohGE` transfer across derived induction/restriction on both sides, homotopical
   flatness and universal balanced-pairing characterization of the free left cap resolution, and
   cross-leaf identification of `leftCapResolution` applied to functor bimodules with derived
   induction and restriction (`DerivedChangeOfRingsCapPackage`).
2. **Section 2 — Cone Exchange, Octahedron & Common Diagonal Algebra**
   (`CommonDiagonal`, `ConeExchange`, `ConeOctahedron`): bigraded equivalences and two-out-of-three
   acyclicity laws for `conePush`, `coneSwap` (with involutivity), `coneHomotopy` (with inverse
   homotopy), `coneOctahedron`, and `coneIncl`; symmetry, reflexivity, arbitrary-bound transfer,
   quasi-fully-faithfulness transfer, and octahedral postcomposition comparison for `CommonDiagonal`
   and `CommonSewing` (`ConeOctahedronCommonDiagonalPackage`).
3. **Section 3 — Width Counit, Diagonal, Cap Map & Pairing Duality**
   (`WidthCounit`, `WidthDiagonal`, `WidthCapMap`, `WidthPairing`): bigraded equivalences across
   `representableConeComparison`, `widthInducedComparison`, `widthDiagonalCapComparison`,
   `widthCapModule`, and `widthPairedCone`; objectwise quasi-isomorphism extraction for
   `widthCapModule` via co-Yoneda naturality; four-way representable triangle equivalences and
   two-sided cap pairing duality (`WidthCounitPairingDualityPackage`).
4. **Section 4 — Width Kan Sewing, Quotient Diagonal, Localizing & Product Bar**
   (`WidthKanSewing`, `WidthQuotientDiagonal`, `WidthLocalizing`, `WidthProductBar`,
   `ChangeOfSewing`): bigraded Kan-sewing equivalences, arbitrary-cap change-of-sewing reduction to
   quotient and completed-quotient sewing, Drinfeld's `IsOldInduced` localizing subcategory closure
   under cones (2-out-of-3), `conePush`, `coneSwap`, `coneHomotopy`, `coneOctahedron`, and
   exhaustive filtrations, the characterization of `IsOldInduced` by `restrictedBarComparison`,
   negative-degree quotient Hom class detection, and propagation of closed even-arrow local
   nilpotence from old-object Homs to induced modules, old-induced modules, quotient cofibers, and
   width-counit bar sources (`WidthKanSewingQuotientPackage`).
5. **Section 5 — Master Width Kan-Sewing & Cone-Octahedron Unifying Assembly**: top-level bundled
   structure `WidthKanSewingConeMasterPackage` and four master theorems uniting all fifteen leaves
   into a single derived change-of-rings, cone-octahedron, and width Kan-sewing interface.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.WidthKanSewingConeAssembly

open TensorProduct DirectSum
open ExoticS4
open ExoticS4.Strict
open ExoticS4.Strict.Bimodule
open ExoticS4.GComplex
open ExoticS4.DGCat

set_option maxSynthPendingDepth 16

/-! ## Foundations: Bigraded quasi-isomorphisms, acyclicity, and local nilpotence -/

section Foundations

variable {k : Type} [CommRing k] {A B C : GComplex k}

/-- Identity chain maps are quasi-isomorphisms. -/
theorem quasiIso_id (A : GComplex k) : (GComplex.Hom.id A).QuasiIso :=
  (GComplex.Hom.id A).quasiIso_of_bijective Function.bijective_id

/-- Quasi-isomorphisms are closed under composition. -/
theorem quasiIso_comp {f : GComplex.Hom A B} {g : GComplex.Hom B C}
    (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso := by
  have hmap : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp g f ξ
  rw [GComplex.Hom.QuasiIso, hmap]
  exact hg.comp hf

/-- Two-out-of-three on the left: if `g ∘ f` and `f` are quasi-isomorphisms, so is `g`. -/
theorem quasiIso_of_comp_left {f : GComplex.Hom A B} {g : GComplex.Hom B C}
    (hcomp : (g.comp f).QuasiIso) (hf : f.QuasiIso) : g.QuasiIso := by
  have hmap : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp g f ξ
  rw [GComplex.Hom.QuasiIso, hmap] at hcomp
  exact (Function.Bijective.of_comp_iff g.mapH hf).mp hcomp

/-- Two-out-of-three on the right: if `g ∘ f` and `g` are quasi-isomorphisms, so is `f`. -/
theorem quasiIso_of_comp_right {f : GComplex.Hom A B} {g : GComplex.Hom B C}
    (hcomp : (g.comp f).QuasiIso) (hg : g.QuasiIso) : f.QuasiIso := by
  have hmap : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp g f ξ
  rw [GComplex.Hom.QuasiIso, hmap] at hcomp
  exact (Function.Bijective.of_comp_iff' hg f.mapH).mp hcomp

/-- Pointwise equal chain maps have the same `QuasiIso` property. -/
theorem quasiIso_congr {f g : GComplex.Hom A B} (h : ∀ x, f.f x = g.f x) :
    f.QuasiIso ↔ g.QuasiIso := by
  have hmap : f.mapH = g.mapH := LinearMap.ext fun ξ => GComplex.Hom.mapH_congr h ξ
  simp only [GComplex.Hom.QuasiIso, hmap]

/-- Quasi-isomorphisms preserve and reflect acyclicity. -/
theorem acyclic_iff_of_quasiIso {f : GComplex.Hom A B} (hf : f.QuasiIso) :
    A.Acyclic ↔ B.Acyclic :=
  ⟨fun hA η => by
    obtain ⟨ξ, rfl⟩ := hf.2 η
    rw [hA ξ, map_zero],
   fun hB ξ => hf.1 ((hB (f.mapH ξ)).trans (map_zero f.mapH).symm)⟩

/-- Acyclicity is equivalent to `Subsingleton A.H`. -/
theorem acyclic_iff_subsingleton_H (A : GComplex k) : A.Acyclic ↔ Subsingleton A.H :=
  ⟨fun h => ⟨fun x y => (h x).trans (h y).symm⟩,
   fun _ x => Subsingleton.elim x 0⟩

/-- A linear equivalence on cohomology preserves and reflects acyclicity. -/
theorem acyclic_iff_of_linearEquiv (e : A.H ≃ₗ[k] B.H) : A.Acyclic ↔ B.Acyclic :=
  ⟨fun hA η => by
    rw [← e.apply_symm_apply η, hA (e.symm η), map_zero],
   fun hB ξ => e.injective ((hB (e ξ)).trans (map_zero e).symm)⟩

/-- Quasi-isomorphisms preserve and reflect cohomological lower bounds `CohGE n`. -/
theorem cohGE_iff_of_quasiIso {f : GComplex.Hom A B} (hf : f.QuasiIso) (n : ℤ) :
    A.CohGE n ↔ B.CohGE n :=
  ⟨fun hA => GComplex.CohGE.of_surjective f hf.2 hA,
   fun hB => GComplex.CohGE.of_injective f hf.1 hB⟩

/-- An acyclic complex satisfies `CohGE n` for every integer `n`. -/
theorem cohGE_of_acyclic {A : GComplex k} (hA : A.Acyclic) (n : ℤ) : A.CohGE n := by
  intro i _
  rw [eq_bot_iff]
  intro ξ _
  exact (Submodule.mem_bot k).mpr (hA ξ)

/-- A chain map is a quasi-isomorphism if and only if its mapping cone is acyclic. -/
theorem quasiIso_iff_acyclic_cone (f : GComplex.Hom A B) :
    f.QuasiIso ↔ (GComplex.cone f).Acyclic :=
  ⟨f.acyclic_cone, f.quasiIso_of_acyclic_cone⟩

/-- Any chain map between two acyclic complexes is a quasi-isomorphism. -/
theorem quasiIso_of_acyclic_both (f : GComplex.Hom A B) (hA : A.Acyclic) (hB : B.Acyclic) :
    f.QuasiIso :=
  ⟨fun {x y} _ => (hA x).trans (hA y).symm,
   fun y => ⟨0, (map_zero f.mapH).trans (hB y).symm⟩⟩

/-- Homogeneous cohomology projection fixes classes already in that bidegree. -/
theorem hproj_of_mem_hdeg (A : GComplex k) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.HProj (h, q) ξ = ξ := by
  obtain ⟨x, hx, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [GComplex.HProj_cls]
  exact A.cls_congr _ _ (A.proj_of_mem (h, q) hdeg)

/-- A quasi-isomorphism restricts to a linear equivalence in every bidegree `(h, q)`. -/
def hdegEquivOfQuasiIso (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) (h q : ℤ) :
    A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  LinearEquiv.ofBijective
    (φ.mapH.restrict fun _ hξ => φ.mapH_mem_Hdeg hξ)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ he => Subtype.ext (hφ.1 (congrArg Subtype.val he)),
     fun ⟨η, hη⟩ => by
       obtain ⟨ξ, hξ⟩ := hφ.2 η
       refine ⟨⟨A.HProj (h, q) ξ, A.HProj_mem (h, q) ξ⟩, Subtype.ext ?_⟩
       change φ.mapH (A.HProj (h, q) ξ) = η
       rw [φ.mapH_HProj, hξ, hproj_of_mem_hdeg B hη]⟩

/-- Evaluating `hdegEquivOfQuasiIso` on a class recovers `φ.mapH`. -/
theorem hdegEquivOfQuasiIso_apply (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) (h q : ℤ)
    (ξ : A.Hdeg h q) : ((hdegEquivOfQuasiIso φ hφ h q ξ : B.Hdeg h q) : B.H) = φ.mapH ξ :=
  rfl

/-- Applying `φ.mapH` to the inverse `hdegEquivOfQuasiIso` recovers the input class. -/
theorem hdegEquivOfQuasiIso_symm_apply (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) (h q : ℤ)
    (η : B.Hdeg h q) :
    φ.mapH ((hdegEquivOfQuasiIso φ hφ h q).symm η : A.H) = (η : B.H) :=
  congrArg Subtype.val ((hdegEquivOfQuasiIso φ hφ h q).apply_symm_apply η)

/-- `hdegEquivOfQuasiIso` is functorial on compositions. -/
theorem hdegEquivOfQuasiIso_comp {f : GComplex.Hom A B} {g : GComplex.Hom B C}
    (hf : f.QuasiIso) (hg : g.QuasiIso) (h q : ℤ) (ξ : A.Hdeg h q) :
    hdegEquivOfQuasiIso (g.comp f) (quasiIso_comp hf hg) h q ξ =
      hdegEquivOfQuasiIso g hg h q (hdegEquivOfQuasiIso f hf h q ξ) := by
  apply Subtype.ext
  exact GComplex.Hom.mapH_comp g f ξ

/-- `hdegEquivOfQuasiIso` on the identity chain map is the identity equivalence. -/
theorem hdegEquivOfQuasiIso_id (A : GComplex k) (h q : ℤ) (ξ : A.Hdeg h q) :
    hdegEquivOfQuasiIso (GComplex.Hom.id A) (quasiIso_id A) h q ξ = ξ := by
  apply Subtype.ext
  exact GComplex.Hom.mapH_id A ξ

/-- Every bidegree cohomology submodule of an acyclic complex vanishes. -/
theorem hdeg_eq_bot_of_acyclic {A : GComplex k} (hA : A.Acyclic) (h q : ℤ) :
    A.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ _
  exact (Submodule.mem_bot k).mpr (hA ξ)

/-- Every bidegree cohomology submodule of an acyclic complex is a subsingleton. -/
theorem hdeg_subsingleton_of_acyclic {A : GComplex k} (hA : A.Acyclic) (h q : ℤ) :
    Subsingleton (A.Hdeg h q) :=
  ⟨fun x y => Subtype.ext ((hA x.val).trans (hA y.val).symm)⟩

/-- A linear equivalence preserves vanishing of submodules (as subsingletons). -/
theorem eq_bot_of_hdeg_equiv_bot {A B : GComplex k} {h q : ℤ}
    (e : A.Hdeg h q ≃ₗ[k] B.Hdeg h q) (hB : B.Hdeg h q = ⊥) : A.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  rw [Submodule.mem_bot]
  have h0 : (e ⟨ξ, hξ⟩ : B.Hdeg h q) = 0 := by
    apply Subtype.ext
    have hmem : ((e ⟨ξ, hξ⟩ : B.Hdeg h q) : B.H) ∈ (⊥ : Submodule k B.H) :=
      hB ▸ (e ⟨ξ, hξ⟩).property
    exact (Submodule.mem_bot k).mp hmem
  have h1 : (⟨ξ, hξ⟩ : A.Hdeg h q) = 0 := e.injective (h0.trans (map_zero e).symm)
  exact congrArg Subtype.val h1

/-- Co-Yoneda naturality detects objectwise quasi-isomorphisms of left dg-module maps from
their induced maps on `barTensor (C.coyoneda a) -` over any commutative ring. -/
theorem leftModule_app_quasiIso_iff_barMap_coyoneda {C : DGCat k} {L L' : C.LeftModule}
    (φ : L.Hom L') (a : C.Obj) :
    (φ.app a).QuasiIso ↔ (barMap (C.coyoneda a) φ).QuasiIso := by
  have hcomm : ∀ x, ((coyonedaAug L' a).comp (barMap (C.coyoneda a) φ)).f x =
      ((φ.app a).comp (coyonedaAug L a)).f x := fun x =>
    LinearMap.congr_fun
      (coyonedaAug_map (L := L) (L' := L') (fun c => (φ.app c).f)
        (fun b c f y => φ.natural b c f y) a) x
  have hcongr := quasiIso_congr hcomm
  constructor
  · intro hφ
    have hcomp : ((φ.app a).comp (coyonedaAug L a)).QuasiIso :=
      quasiIso_comp (coyonedaAug_quasiIso L a) hφ
    exact quasiIso_of_comp_right (hcongr.mpr hcomp) (coyonedaAug_quasiIso L' a)
  · intro hbar
    have hcomp : ((coyonedaAug L' a).comp (barMap (C.coyoneda a) φ)).QuasiIso :=
      quasiIso_comp hbar (coyonedaAug_quasiIso L' a)
    exact quasiIso_of_comp_left (hcongr.mp hcomp) (coyonedaAug_quasiIso L a)

/-- Local nilpotence of a linear endomorphism: every vector is killed by a finite power. -/
def LocallyNilpotentEnd {V : Type*} [AddCommGroup V] [Module k V] (T : Module.End k V) : Prop :=
  ∀ v : V, ∃ r : ℕ, (T ^ r) v = 0

/-- Intertwining a linear equivalence conjugates iterates of endomorphisms. -/
theorem linearEquiv_conj_pow {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] W)
    (T₁ : Module.End k V) (T₂ : Module.End k W)
    (hconj : ∀ v, e (T₁ v) = T₂ (e v)) :
    ∀ (r : ℕ) (v : V), e ((T₁ ^ r) v) = (T₂ ^ r) (e v)
  | 0, _ => rfl
  | r + 1, v => by
      simp only [pow_succ', mul_apply_eq_comp]
      rw [hconj, linearEquiv_conj_pow e T₁ T₂ hconj r v]

/-- Local nilpotence transfers across any linear equivalence intertwining two endomorphisms. -/
theorem locallyNilpotentEnd_iff_of_conj {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] W)
    (T₁ : Module.End k V) (T₂ : Module.End k W)
    (hconj : ∀ v, e (T₁ v) = T₂ (e v)) :
    LocallyNilpotentEnd T₁ ↔ LocallyNilpotentEnd T₂ := by
  constructor
  · intro h₁ w
    obtain ⟨r, hr⟩ := h₁ (e.symm w)
    refine ⟨r, ?_⟩
    have h := linearEquiv_conj_pow e T₁ T₂ hconj r (e.symm w)
    rw [hr, map_zero, e.apply_symm_apply] at h
    exact h.symm
  · intro h₂ v
    obtain ⟨r, hr⟩ := h₂ (e v)
    refine ⟨r, ?_⟩
    have h := linearEquiv_conj_pow e T₁ T₂ hconj r v
    rw [hr] at h
    exact e.injective (h.trans (map_zero e).symm)

end Foundations

/-! ## Section 1: Change of rings, derived change of rings, and derived cap-tensor package -/

section ChangeOfRingsAndDerivedCapTensor

section RingLevel

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Objectwise bigraded cohomology equivalence for `DGFunctor.tensorRightAug`, valid over any
commutative ring `k`. -/
def tensorRightAugHdegEquiv (F : DGFunctor C D) (M : D.RightModule)
    (c : C.Obj) (h q : ℤ) :
    (((Bimodule.ofFunctor F).tensorRight M).obj c).Hdeg h q ≃ₗ[k]
      ((F.restrictRight M).obj c).Hdeg h q :=
  hdegEquivOfQuasiIso ((F.tensorRightAug M).app c) (F.tensorRightAug_quasiIso M c) h q

/-- Objectwise acyclicity of `(Bimodule.ofFunctor F).tensorRight M` is equivalent to objectwise
acyclicity of `F.restrictRight M` over any commutative ring. -/
theorem tensorRight_acyclic_iff (F : DGFunctor C D) (M : D.RightModule) (c : C.Obj) :
    (((Bimodule.ofFunctor F).tensorRight M).obj c).Acyclic ↔
      ((F.restrictRight M).obj c).Acyclic :=
  acyclic_iff_of_quasiIso (F.tensorRightAug_quasiIso M c)

/-- Global objectwise acyclicity equivalence between `tensorRight` and `restrictRight`. -/
theorem tensorRight_forall_acyclic_iff (F : DGFunctor C D) (M : D.RightModule) :
    (∀ c, (((Bimodule.ofFunctor F).tensorRight M).obj c).Acyclic) ↔
      (∀ c, (M.obj (F.obj c)).Acyclic) :=
  forall_congr' fun c => tensorRight_acyclic_iff F M c

/-- On length-zero double-pair generators, `derivedChangeOfRings` and `changeOfRingsAug` produce
the exact same restricted bar pair after the right `D`-action. -/
theorem derivedChangeOfRings_eq_changeOfRingsAug_on_pairs (F : DGFunctor C D)
    (M : D.RightModule) (X : C.LeftModule) (c : C.Obj) (d : D.Obj)
    (m : (M.obj d).V) (f : (D.Hom (F.obj c) d).V) (x : (X.obj c).V) :
    (F.derivedChangeOfRings M X).f
        ((barPair M (F.induceLeft X) d).f
          (m ⊗ₜ[k] (barPair ((Bimodule.ofFunctor F).right d) X c).f (f ⊗ₜ[k] x))) =
      (F.changeOfRingsAug M X).f
        ((barPair ((Bimodule.ofFunctor F).tensorRight M) X c).f
          (((barPair M ((Bimodule.ofFunctor F).left c) d).f (m ⊗ₜ[k] f)) ⊗ₜ[k] x)) :=
  (F.derivedChangeOfRings_pair M X c d m f x).trans
    (F.changeOfRingsAug_pair M X c d m f x).symm

end RingLevel

section FieldLevel

variable {k : Type} [Field k] {C D E Fcat : DGCat k}

/-- Objectwise quasi-isomorphism for `DGFunctor.tensorLeftAug` (the right-handed counterpart of
`tensorRightAug`). -/
theorem tensorLeftAug_quasiIso (F : DGFunctor C D) (P : D.LeftModule) (c : C.Obj) :
    ((F.tensorLeftAug P).app c).QuasiIso :=
  coyonedaAug_quasiIso P (F.obj c)

/-- Bigraded equivalence induced by `DGFunctor.tensorLeftAug`. -/
def tensorLeftAugHdegEquiv (F : DGFunctor C D) (P : D.LeftModule) (c : C.Obj) (h q : ℤ) :
    ((((Bimodule.diagonal D).restrictTarget F).tensorLeft P).obj c).Hdeg h q ≃ₗ[k]
      ((F.restrictLeft P).obj c).Hdeg h q :=
  hdegEquivOfQuasiIso ((F.tensorLeftAug P).app c) (tensorLeftAug_quasiIso F P c) h q

/-- `tensorLeftAug` preserves and reflects objectwise `CohGE n`. -/
theorem tensorLeft_cohGE_iff (F : DGFunctor C D) (P : D.LeftModule) (n : ℤ) :
    (((Bimodule.diagonal D).restrictTarget F).tensorLeft P).CohGE n ↔
      (F.restrictLeft P).CohGE n :=
  forall_congr' fun c => cohGE_iff_of_quasiIso (tensorLeftAug_quasiIso F P c) n

/-- Over a field, `DGFunctor.changeOfRingsAug` is a quasi-isomorphism. -/
theorem changeOfRingsAug_quasiIso (F : DGFunctor C D) (M : D.RightModule) (X : C.LeftModule) :
    (F.changeOfRingsAug M X).QuasiIso :=
  barMapRight_quasiIso (F.tensorRightAug M) X (F.tensorRightAug_quasiIso M)

/-- Bigraded cohomology equivalence for `DGFunctor.changeOfRingsAug`. -/
def changeOfRingsAugHdegEquiv (F : DGFunctor C D) (M : D.RightModule) (X : C.LeftModule)
    (h q : ℤ) :
    (barTensor ((Bimodule.ofFunctor F).tensorRight M) X).Hdeg h q ≃ₗ[k]
      (barTensor (F.restrictRight M) X).Hdeg h q :=
  hdegEquivOfQuasiIso (F.changeOfRingsAug M X) (changeOfRingsAug_quasiIso F M X) h q

/-- Bigraded cohomology equivalence for `DGFunctor.derivedChangeOfRings`:
`(barTensor M (F.induceLeft X)).Hdeg h q ≃ₗ[k] (barTensor (F.restrictRight M) X).Hdeg h q`. -/
def derivedChangeOfRingsHdegEquiv (F : DGFunctor C D) (M : D.RightModule) (X : C.LeftModule)
    (h q : ℤ) :
    (barTensor M (F.induceLeft X)).Hdeg h q ≃ₗ[k] (barTensor (F.restrictRight M) X).Hdeg h q :=
  hdegEquivOfQuasiIso (F.derivedChangeOfRings M X) (F.derivedChangeOfRings_quasiIso M X) h q

/-- Acyclicity equivalence for derived change of rings on left induction. -/
theorem derivedChangeOfRings_acyclic_iff (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) :
    (barTensor M (F.induceLeft X)).Acyclic ↔ (barTensor (F.restrictRight M) X).Acyclic :=
  acyclic_iff_of_quasiIso (F.derivedChangeOfRings_quasiIso M X)

/-- Derived left induction preserves objectwise quasi-isomorphisms of left modules. -/
def induceLeftMap (F : DGFunctor C D) {X X' : C.LeftModule} (ψ : X.Hom X') :
    (F.induceLeft X).Hom (F.induceLeft X') where
  app d := barMap ((Bimodule.ofFunctor F).right d) ψ
  natural a b f x :=
    let G := Bimodule.ofFunctor F
    have h₁ := congrArg (barMap (G.right b) ψ).f (G.tensorLeft_actL X a b f x)
    have h₂ := (LinearMap.congr_fun
      (barMapFirst_barMapV (M := G.right a) (M' := G.right b)
        (fun c => (G.left c).actL a b f)
        (L := X) (L' := X') (fun c => (ψ.app c).f)) x).symm
    have h₃ := (G.tensorLeft_actL X' a b f ((barMap (G.right a) ψ).f x)).symm
    h₁.trans (h₂.trans h₃)

/-- `induceLeftMap` sends objectwise quasi-isomorphisms to objectwise quasi-isomorphisms. -/
theorem induceLeftMap_quasiIso (F : DGFunctor C D) {X X' : C.LeftModule} (ψ : X.Hom X')
    (hψ : ∀ c, (ψ.app c).QuasiIso) (d : D.Obj) :
    ((induceLeftMap F ψ).app d).QuasiIso :=
  barMap_quasiIso ((Bimodule.ofFunctor F).right d) ψ hψ

/-- Derived left induction transfers objectwise acyclicity from `X` to `F.induceLeft X`. -/
theorem induceLeft_acyclic_of_acyclic (F : DGFunctor C D) {X : C.LeftModule}
    (hX : ∀ c, (X.obj c).Acyclic) (d : D.Obj) : ((F.induceLeft X).obj d).Acyclic :=
  barTensor_acyclic ((Bimodule.ofFunctor F).right d) X hX

/-- The right-handed derived change-of-rings chain map
`barTensor (F.induceRight T) P → barTensor T (F.restrictLeft P)`. -/
def derivedChangeOfRingsRight (F : DGFunctor C D) (T : C.RightModule) (P : D.LeftModule) :
    GComplex.Hom (barTensor (F.induceRight T) P) (barTensor T (F.restrictLeft P)) :=
  (barMap T (F.tensorLeftAug P)).comp
    (Bimodule.barAssocInv P.asBimodule ((Bimodule.diagonal D).restrictTarget F) T.asBimodule () ())

/-- The right-handed derived change-of-rings chain map is a quasi-isomorphism over a field. -/
theorem derivedChangeOfRingsRight_quasiIso (F : DGFunctor C D) (T : C.RightModule)
    (P : D.LeftModule) :
    (derivedChangeOfRingsRight F T P).QuasiIso :=
  quasiIso_comp
    (Bimodule.barAssocInv_quasiIso P.asBimodule
      ((Bimodule.diagonal D).restrictTarget F) T.asBimodule () ())
    (barMap_quasiIso T (F.tensorLeftAug P) (tensorLeftAug_quasiIso F P))

/-- Bigraded cohomology equivalence for right-handed derived change of rings. -/
def derivedChangeOfRingsRightHdegEquiv (F : DGFunctor C D) (T : C.RightModule)
    (P : D.LeftModule) (h q : ℤ) :
    (barTensor (F.induceRight T) P).Hdeg h q ≃ₗ[k] (barTensor T (F.restrictLeft P)).Hdeg h q :=
  hdegEquivOfQuasiIso (derivedChangeOfRingsRight F T P)
    (derivedChangeOfRingsRight_quasiIso F T P) h q

/-- Acyclicity equivalence for right-handed derived change of rings. -/
theorem derivedChangeOfRingsRight_acyclic_iff (F : DGFunctor C D) (T : C.RightModule)
    (P : D.LeftModule) :
    (barTensor (F.induceRight T) P).Acyclic ↔ (barTensor T (F.restrictLeft P)).Acyclic :=
  acyclic_iff_of_quasiIso (derivedChangeOfRingsRight_quasiIso F T P)

/-- Bigraded equivalence for the free left cap resolution augmentation `leftCapResolutionAug`. -/
def leftCapResolutionHdegEquiv (P : Bimodule E C) (a : E.Obj) (c : C.Obj) (h q : ℤ) :
    (P.leftCapResolution.obj a c).Hdeg h q ≃ₗ[k] (P.obj a c).Hdeg h q :=
  hdegEquivOfQuasiIso ((leftCapResolutionAug P).app a c) (rightUnitHom_quasiIso P a c) h q

/-- Bigraded equivalence for the augmentation arm of `leftCapTensor_zigzag`. -/
def leftCapResolutionTensorAugHdegEquiv (P : Bimodule E C) (Q : Bimodule C Fcat)
    (a : E.Obj) (b : Fcat.Obj) (h q : ℤ) :
    ((P.leftCapResolution.tensor Q).obj a b).Hdeg h q ≃ₗ[k] ((P.tensor Q).obj a b).Hdeg h q :=
  hdegEquivOfQuasiIso (((leftCapResolutionAug P).tensor (Bimodule.Hom.id Q)).app a b)
    (leftCapResolution_tensor_quasiIso P Q a b) h q

/-- Bigraded equivalence for the reassociation-and-left-unit arm `leftCapTensorComparison`. -/
def leftCapTensorComparisonHdegEquiv (P : Bimodule E C) (Q : Bimodule C Fcat)
    (a : E.Obj) (b : Fcat.Obj) (h q : ℤ) :
    ((P.leftCapResolution.tensor Q).obj a b).Hdeg h q ≃ₗ[k] ((P.tensor Q).obj a b).Hdeg h q :=
  hdegEquivOfQuasiIso ((leftCapTensorComparison P Q).app a b)
    (leftCapTensorComparison_quasiIso P Q a b) h q

/-- Comparing the two arms of `leftCapTensor_zigzag` gives a canonical bigraded self-equivalence
on `((P.tensor Q).obj a b).Hdeg h q`. -/
def leftCapTensorZigzagSelfHdegEquiv (P : Bimodule E C) (Q : Bimodule C Fcat)
    (a : E.Obj) (b : Fcat.Obj) (h q : ℤ) :
    ((P.tensor Q).obj a b).Hdeg h q ≃ₗ[k] ((P.tensor Q).obj a b).Hdeg h q :=
  (leftCapResolutionTensorAugHdegEquiv P Q a b h q).symm.trans
    (leftCapTensorComparisonHdegEquiv P Q a b h q)

/-- Acyclicity invariance across the derived cap-tensor resolution. -/
theorem leftCapTensor_acyclic_iff (P : Bimodule E C) (Q : Bimodule C Fcat)
    (a : E.Obj) (b : Fcat.Obj) :
    ((P.leftCapResolution.tensor Q).obj a b).Acyclic ↔ ((P.tensor Q).obj a b).Acyclic :=
  acyclic_iff_of_quasiIso (leftCapTensorComparison_quasiIso P Q a b)

/-- Cohomological lower-bound invariance across the derived cap-tensor resolution. -/
theorem leftCapTensor_cohGE_iff (P : Bimodule E C) (Q : Bimodule C Fcat)
    (a : E.Obj) (b : Fcat.Obj) (n : ℤ) :
    ((P.leftCapResolution.tensor Q).obj a b).CohGE n ↔ ((P.tensor Q).obj a b).CohGE n :=
  cohGE_iff_of_quasiIso (leftCapTensorComparison_quasiIso P Q a b) n

/-- Homotopical flatness of cap tensoring: objectwise quasi-isomorphisms of right caps induce
bigraded equivalences on the balanced tensor. -/
def leftCapTensorRightHdegEquiv (P : Bimodule E C) {Q Q' : Bimodule C Fcat}
    (ψ : Bimodule.Hom Q Q') (hψ : ∀ c b, (ψ.app c b).QuasiIso)
    (a : E.Obj) (b : Fcat.Obj) (h q : ℤ) :
    ((P.tensor Q).obj a b).Hdeg h q ≃ₗ[k] ((P.tensor Q').obj a b).Hdeg h q :=
  hdegEquivOfQuasiIso (((Bimodule.Hom.id P).tensor ψ).app a b)
    (leftCapTensor_right_quasiIso P ψ hψ a b) h q

/-- Homotopical flatness preserves acyclicity and cohomological bounds in the right cap. -/
theorem leftCapTensor_right_acyclic_and_cohGE_iff (P : Bimodule E C) {Q Q' : Bimodule C Fcat}
    (ψ : Bimodule.Hom Q Q') (hψ : ∀ c b, (ψ.app c b).QuasiIso)
    (a : E.Obj) (b : Fcat.Obj) (n : ℤ) :
    (((P.tensor Q).obj a b).Acyclic ↔ ((P.tensor Q').obj a b).Acyclic) ∧
    (((P.tensor Q).obj a b).CohGE n ↔ ((P.tensor Q').obj a b).CohGE n) :=
  ⟨acyclic_iff_of_quasiIso (leftCapTensor_right_quasiIso P ψ hψ a b),
   cohGE_iff_of_quasiIso (leftCapTensor_right_quasiIso P ψ hψ a b) n⟩

/-- Cross-leaf bridge (`DerivedCapTensor` + `ChangeOfRings`): resolving the functor bimodule
`Bimodule.ofFunctor F` via `leftCapResolution` and tensoring with `M.asBimodule` computes the
restricted right module `F.restrictRight M` in every bidegree `(h, q)`. -/
def ofFunctorLeftCapResolutionTensorHdegEquiv (F : DGFunctor C D) (M : D.RightModule)
    (c : C.Obj) (h q : ℤ) :
    ((((Bimodule.ofFunctor F).leftCapResolution).tensor M.asBimodule).obj c ()).Hdeg h q ≃ₗ[k]
      ((F.restrictRight M).obj c).Hdeg h q :=
  (leftCapTensorComparisonHdegEquiv (Bimodule.ofFunctor F) M.asBimodule c () h q).trans
    (tensorRightAugHdegEquiv F M c h q)

/-- Cross-leaf bridge (`DerivedCapTensor` + `DerivedChangeOfRings`): resolving `X.asBimodule`
via `leftCapResolution` and tensoring with `Bimodule.ofFunctor F` computes the derived induced
module `F.induceLeft X` in every bidegree `(h, q)`. -/
def leftCapResolutionInduceLeftHdegEquiv (F : DGFunctor C D) (X : C.LeftModule)
    (d : D.Obj) (h q : ℤ) :
    ((X.asBimodule.leftCapResolution.tensor (Bimodule.ofFunctor F)).obj () d).Hdeg h q ≃ₗ[k]
      ((F.induceLeft X).obj d).Hdeg h q :=
  leftCapTensorComparisonHdegEquiv X.asBimodule (Bimodule.ofFunctor F) () d h q

/-- Cross-leaf bridge (`DerivedCapTensor` + `DerivedChangeOfRings`): resolving the functor
bimodule on the left preserves `barTensor M -` with `F.restrictRight M` after testing against
`X.asBimodule`. -/
def leftCapResolutionDerivedChangeOfRingsHdegEquiv (F : DGFunctor C D)
    (M : D.RightModule) (X : C.LeftModule) (h q : ℤ) :
    (((X.asBimodule.tensor (Bimodule.ofFunctor F)).leftCapResolution.tensor
        M.asBimodule).obj () ()).Hdeg h q ≃ₗ[k]
      (barTensor (F.restrictRight M) X).Hdeg h q :=
  (leftCapTensorComparisonHdegEquiv (X.asBimodule.tensor (Bimodule.ofFunctor F))
      M.asBimodule () () h q).trans
    (derivedChangeOfRingsHdegEquiv F M X h q)

/-- Universal chain-map lift induced by a balanced family of chain maps out of the resolved cap
tensor `(Q.obj d b).tensor (P.leftCapResolution.obj a d)` (`DerivedCapTensor`). -/
def leftCapTensorPairLiftHom (P : Bimodule E C) (Q : Bimodule C Fcat)
    (a : E.Obj) (b : Fcat.Obj) (Z : GComplex k)
    (β : ∀ d, GComplex.Hom ((Q.obj d b).tensor (P.leftCapResolution.obj a d)) Z)
    (hβ : ∀ d e m f p, (β d).f ((Q.right b).actR d e m f ⊗ₜ[k] p) =
      (β e).f (m ⊗ₜ[k] (P.leftCapResolution.left a).actL d e f p)) :
    GComplex.Hom ((P.tensor Q).obj a b) Z :=
  Classical.choose (leftCapTensorPair_universal_hom P Q a b Z β hβ)

/-- Evaluating `leftCapTensorPairLiftHom` on the universal pairing `leftCapTensorPair` recovers
the given balanced family `β`. -/
theorem leftCapTensorPairLiftHom_pair (P : Bimodule E C) (Q : Bimodule C Fcat)
    (a : E.Obj) (b : Fcat.Obj) (Z : GComplex k)
    (β : ∀ d, GComplex.Hom ((Q.obj d b).tensor (P.leftCapResolution.obj a d)) Z)
    (hβ : ∀ d e m f p, (β d).f ((Q.right b).actR d e m f ⊗ₜ[k] p) =
      (β e).f (m ⊗ₜ[k] (P.leftCapResolution.left a).actL d e f p))
    (d : C.Obj) (m : (Q.obj d b).V) (p : (P.leftCapResolution.obj a d).V) :
    (leftCapTensorPairLiftHom P Q a b Z β hβ).f
        ((leftCapTensorPair P Q a b d).f (m ⊗ₜ[k] p)) =
      (β d).f (m ⊗ₜ[k] p) :=
  (Classical.choose_spec (leftCapTensorPair_universal_hom P Q a b Z β hβ)).1 d m p

/-- Uniqueness of `leftCapTensorPairLiftHom`: any chain map agreeing with `β` on
`leftCapTensorPair` equals `leftCapTensorPairLiftHom`. -/
theorem leftCapTensorPairLiftHom_unique (P : Bimodule E C) (Q : Bimodule C Fcat)
    (a : E.Obj) (b : Fcat.Obj) (Z : GComplex k)
    (β : ∀ d, GComplex.Hom ((Q.obj d b).tensor (P.leftCapResolution.obj a d)) Z)
    (hβ : ∀ d e m f p, (β d).f ((Q.right b).actR d e m f ⊗ₜ[k] p) =
      (β e).f (m ⊗ₜ[k] (P.leftCapResolution.left a).actL d e f p))
    (g : GComplex.Hom ((P.tensor Q).obj a b) Z)
    (hg : ∀ d m p, g.f ((leftCapTensorPair P Q a b d).f (m ⊗ₜ[k] p)) = (β d).f (m ⊗ₜ[k] p)) :
    g = leftCapTensorPairLiftHom P Q a b Z β hβ :=
  (Classical.choose_spec (leftCapTensorPair_universal_hom P Q a b Z β hβ)).2 g hg

/-- Applying the universal lift to the identity pairing `leftCapTensorPair` itself recovers the
identity chain map on `(P.tensor Q).obj a b`. -/
theorem leftCapTensorPairLiftHom_self (P : Bimodule E C) (Q : Bimodule C Fcat)
    (a : E.Obj) (b : Fcat.Obj) :
    leftCapTensorPairLiftHom P Q a b ((P.tensor Q).obj a b)
      (leftCapTensorPair P Q a b) (leftCapTensorPair_balance P Q a b) =
      GComplex.Hom.id ((P.tensor Q).obj a b) :=
  (leftCapTensorPairLiftHom_unique P Q a b ((P.tensor Q).obj a b)
    (leftCapTensorPair P Q a b) (leftCapTensorPair_balance P Q a b)
    (GComplex.Hom.id _) (fun _ _ _ => rfl)).symm

/-- Bundled Section 1 package uniting `ChangeOfRings`, `DerivedChangeOfRings`, and
`DerivedCapTensor` for a dg functor `F : C → D`, right test module `M`, and left module `X`. -/
structure DerivedChangeOfRingsCapPackage (F : DGFunctor C D)
    (M : D.RightModule) (X : C.LeftModule) where
  /-- Representable right-module augmentation `(D(F-, -) ⊗ M) → M|_C`. -/
  rightAug : ((Bimodule.ofFunctor F).tensorRight M).Hom (F.restrictRight M)
  /-- Objectwise quasi-isomorphism of `rightAug`. -/
  rightAug_qi : ∀ c, (rightAug.app c).QuasiIso
  /-- Reassociated change-of-rings augmentation `(D(F-, -) ⊗ M) ⊗ X → M|_C ⊗ X`. -/
  barAug : GComplex.Hom (barTensor ((Bimodule.ofFunctor F).tensorRight M) X)
    (barTensor (F.restrictRight M) X)
  /-- Quasi-isomorphism of `barAug`. -/
  barAug_qi : barAug.QuasiIso
  /-- Full derived change-of-rings chain map `M ⊗ (D ⊗_C X) → M|_C ⊗ X`. -/
  changeOfRings : GComplex.Hom (barTensor M (F.induceLeft X)) (barTensor (F.restrictRight M) X)
  /-- Quasi-isomorphism of `changeOfRings`. -/
  changeOfRings_qi : changeOfRings.QuasiIso
  /-- Derived cap-tensor comparison on the resolved functor bimodule. -/
  capComparison : Bimodule.Hom
    (((Bimodule.ofFunctor F).leftCapResolution).tensor M.asBimodule)
    ((Bimodule.ofFunctor F).tensor M.asBimodule)
  /-- Objectwise quasi-isomorphism of `capComparison`. -/
  capComparison_qi : ∀ c, (capComparison.app c ()).QuasiIso

/-- Canonical constructor for `DerivedChangeOfRingsCapPackage`. -/
def mkDerivedChangeOfRingsCapPackage (F : DGFunctor C D)
    (M : D.RightModule) (X : C.LeftModule) :
    DerivedChangeOfRingsCapPackage F M X where
  rightAug := F.tensorRightAug M
  rightAug_qi := F.tensorRightAug_quasiIso M
  barAug := F.changeOfRingsAug M X
  barAug_qi := changeOfRingsAug_quasiIso F M X
  changeOfRings := F.derivedChangeOfRings M X
  changeOfRings_qi := F.derivedChangeOfRings_quasiIso M X
  capComparison := leftCapTensorComparison (Bimodule.ofFunctor F) M.asBimodule
  capComparison_qi c := leftCapTensorComparison_quasiIso (Bimodule.ofFunctor F) M.asBimodule c ()

namespace DerivedChangeOfRingsCapPackage

variable {F : DGFunctor C D} {M : D.RightModule} {X : C.LeftModule}

/-- Four-way bigraded cohomology summary of `DerivedChangeOfRingsCapPackage`. -/
def hdegEquiv (P : DerivedChangeOfRingsCapPackage F M X) (h q : ℤ) :
    (barTensor M (F.induceLeft X)).Hdeg h q ≃ₗ[k] (barTensor (F.restrictRight M) X).Hdeg h q :=
  hdegEquivOfQuasiIso P.changeOfRings P.changeOfRings_qi h q

/-- Simultaneous acyclicity and `CohGE` transfer across all four comparisons in
`DerivedChangeOfRingsCapPackage`. -/
theorem transfer_acyclic_and_cohGE (P : DerivedChangeOfRingsCapPackage F M X) (n : ℤ) :
    ((barTensor M (F.induceLeft X)).Acyclic ↔ (barTensor (F.restrictRight M) X).Acyclic) ∧
    ((barTensor M (F.induceLeft X)).CohGE n ↔ (barTensor (F.restrictRight M) X).CohGE n) ∧
    (((Bimodule.ofFunctor F).tensorRight M).CohGE n ↔ (F.restrictRight M).CohGE n) ∧
    (∀ c, ((((Bimodule.ofFunctor F).leftCapResolution).tensor M.asBimodule).obj c ()).Acyclic ↔
      ((F.restrictRight M).obj c).Acyclic) :=
  ⟨acyclic_iff_of_quasiIso P.changeOfRings_qi,
   cohGE_iff_of_quasiIso P.changeOfRings_qi n,
   F.tensorRight_cohGE_iff M n,
   fun c => (acyclic_iff_of_quasiIso (P.capComparison_qi c)).trans
     (acyclic_iff_of_quasiIso (P.rightAug_qi c))⟩

end DerivedChangeOfRingsCapPackage

end FieldLevel

end ChangeOfRingsAndDerivedCapTensor

/-! ## Section 2: Cone exchange, octahedron, and common diagonal algebra -/

section ConeOctahedronAndCommonDiagonal

section ConeRingLevel

variable {k : Type} [CommRing k]

/-- Bigraded equivalence induced by the cancellation theorem `coneIncl_coneIncl_quasiIso`. -/
def coneCancellationHdegEquiv {A B M : GComplex k} (f : GComplex.Hom A M)
    (g : GComplex.Hom B (GComplex.cone f))
    (hinj : ∀ y' : B.V, B.d y' = 0 → (∃ u, A.d u = (g.f y').1) → ∃ w', B.d w' = y')
    (hsurj : ∀ y : A.V, A.d y = 0 → ∃ v' u, B.d v' = 0 ∧ y = (g.f v').1 + A.d u)
    (h q : ℤ) :
    M.Hdeg h q ≃ₗ[k] (GComplex.cone g).Hdeg h q :=
  hdegEquivOfQuasiIso ((GComplex.coneIncl g).comp (GComplex.coneIncl f))
    (GComplex.coneIncl_coneIncl_quasiIso f g hinj hsurj) h q

/-- Bigraded equivalence for `GComplex.coneOctahedron`: the cone of the comparison map
`cone ψ → cone χ` is canonically equivalent to `cone φ` in every bidegree `(h, q)`. -/
def gcomplexConeOctahedronHdegEquiv {A N M : GComplex k} (ψ : GComplex.Hom A N)
    (χ : GComplex.Hom A M) (φ : GComplex.Hom N M)
    (w : ∀ a, φ.f (ψ.f a) = χ.f ((GComplex.Hom.id A).f a)) (h q : ℤ) :
    (GComplex.cone (GComplex.coneComparison ψ χ (GComplex.Hom.id A) φ w)).Hdeg h q ≃ₗ[k]
      (GComplex.cone φ).Hdeg h q :=
  hdegEquivOfQuasiIso (GComplex.coneOctahedron ψ χ φ w)
    (GComplex.coneOctahedron_quasiIso ψ χ φ w) h q

/-- Octahedral quasi-isomorphism criterion at the complex level: for a commutative triangle
`χ = φ ∘ ψ`, the induced cone map `cone ψ → cone χ` is a quasi-isomorphism if and only if
`φ` is a quasi-isomorphism. -/
theorem gcomplexConeComparison_quasiIso_iff_of_octahedron {A N M : GComplex k}
    (ψ : GComplex.Hom A N) (χ : GComplex.Hom A M) (φ : GComplex.Hom N M)
    (w : ∀ a, φ.f (ψ.f a) = χ.f ((GComplex.Hom.id A).f a)) :
    (GComplex.coneComparison ψ χ (GComplex.Hom.id A) φ w).QuasiIso ↔ φ.QuasiIso :=
  (quasiIso_iff_acyclic_cone _).trans
    ((acyclic_iff_of_quasiIso (GComplex.coneOctahedron_quasiIso ψ χ φ w)).trans
      (quasiIso_iff_acyclic_cone φ).symm)

/-- Bigraded equivalence for target inclusion into the cone of a map from an acyclic complex. -/
def coneInclAcyclicHdegEquiv {A M : GComplex k} (f : GComplex.Hom A M) (hA : A.Acyclic)
    (h q : ℤ) :
    M.Hdeg h q ≃ₗ[k] (GComplex.cone f).Hdeg h q :=
  hdegEquivOfQuasiIso (GComplex.coneIncl f) (GComplex.coneIncl_quasiIso_of_acyclic f hA) h q

variable {C : DGCat k}

/-- Bigraded equivalence induced by `LeftModule.conePush` along an objectwise quasi-isomorphism. -/
def leftModuleConePushHdegEquiv {A M M' : C.LeftModule} (ψ : A.Hom M) (φ : M.Hom M')
    (hφ : ∀ c, (φ.app c).QuasiIso) (c : C.Obj) (h q : ℤ) :
    ((LeftModule.cone ψ).obj c).Hdeg h q ≃ₗ[k] ((LeftModule.cone (φ.comp ψ)).obj c).Hdeg h q :=
  hdegEquivOfQuasiIso ((LeftModule.conePush ψ φ).app c)
    (LeftModule.conePush_quasiIso ψ φ hφ c) h q

/-- Bigraded equivalence for `LeftModule.coneUnshiftZero`. -/
def leftModuleConeUnshiftZeroHdegEquiv (N : C.LeftModule) (X : C.Obj) (u : (N.obj X).V)
    (hu : (N.obj X).d u = 0) (hdeg : u ∈ (N.obj X).deg 0 0) (c : C.Obj) (h q : ℤ) :
    ((LeftModule.cone (N.ofShiftedElement X 0 0 u hu hdeg)).obj c).Hdeg h q ≃ₗ[k]
      ((LeftModule.cone (N.ofElement X u hu hdeg)).obj c).Hdeg h q :=
  hdegEquivOfQuasiIso ((N.coneUnshiftZero X u hu hdeg).app c)
    (N.coneUnshiftZero_quasiIso X u hu hdeg c) h q

/-- `LeftModule.coneSwap` is involutive on chains: swapping twice recovers the identity map. -/
theorem leftModuleConeSwap_involutive {A B M : C.LeftModule} (ψ : A.Hom M) (ψ' : B.Hom M)
    (c : C.Obj) (x : ((LeftModule.cone ((LeftModule.coneIncl ψ).comp ψ')).obj c).V) :
    ((LeftModule.coneSwap ψ' ψ).app c).f (((LeftModule.coneSwap ψ ψ').app c).f x) = x := by
  obtain ⟨y', y, z⟩ := x
  rfl

/-- Bigraded equivalence for `LeftModule.coneSwap`. -/
def leftModuleConeSwapHdegEquiv {A B M : C.LeftModule} (ψ : A.Hom M) (ψ' : B.Hom M)
    (c : C.Obj) (h q : ℤ) :
    ((LeftModule.cone ((LeftModule.coneIncl ψ).comp ψ')).obj c).Hdeg h q ≃ₗ[k]
      ((LeftModule.cone ((LeftModule.coneIncl ψ').comp ψ)).obj c).Hdeg h q :=
  hdegEquivOfQuasiIso ((LeftModule.coneSwap ψ ψ').app c)
    (LeftModule.coneSwap_quasiIso ψ ψ' c) h q

/-- The inverse homotopy of `LeftModule.coneHomotopy` obtained by negating the witness `w`. -/
def leftModuleConeHomotopySymm {N : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ₁ ψ₂ : ((C.yoneda X).bishift a b).Hom N) (w : (N.obj X).V)
    (hw : (N.obj X).d w = ψ₂.unitImage - ψ₁.unitImage) (hdeg : w ∈ (N.obj X).deg (a - 1) b) :
    (LeftModule.cone ψ₂).Hom (LeftModule.cone ψ₁) :=
  LeftModule.coneHomotopy ψ₂ ψ₁ (-w)
    (by rw [map_neg, hw, neg_sub]) (neg_mem hdeg)

/-- `leftModuleConeHomotopySymm` is a strict chain-level inverse to `LeftModule.coneHomotopy`. -/
theorem leftModuleConeHomotopy_left_inv {N : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ₁ ψ₂ : ((C.yoneda X).bishift a b).Hom N) (w : (N.obj X).V)
    (hw : (N.obj X).d w = ψ₂.unitImage - ψ₁.unitImage) (hdeg : w ∈ (N.obj X).deg (a - 1) b)
    (c : C.Obj) (x : ((LeftModule.cone ψ₁).obj c).V) :
    ((leftModuleConeHomotopySymm ψ₁ ψ₂ w hw hdeg).app c).f
      (((LeftModule.coneHomotopy ψ₁ ψ₂ w hw hdeg).app c).f x) = x := by
  obtain ⟨y, z⟩ := x
  change (y, (z - N.actL X c ((C.Hom X c).sgn y) w) -
      N.actL X c ((C.Hom X c).sgn y) (-w)) = (y, z)
  rw [map_neg, sub_neg_eq_add, sub_add_cancel]

/-- Bigraded equivalence for `LeftModule.coneHomotopy`. -/
def leftModuleConeHomotopyHdegEquiv {N : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ₁ ψ₂ : ((C.yoneda X).bishift a b).Hom N) (w : (N.obj X).V)
    (hw : (N.obj X).d w = ψ₂.unitImage - ψ₁.unitImage) (hdeg : w ∈ (N.obj X).deg (a - 1) b)
    (c : C.Obj) (h q : ℤ) :
    ((LeftModule.cone ψ₁).obj c).Hdeg h q ≃ₗ[k] ((LeftModule.cone ψ₂).obj c).Hdeg h q :=
  hdegEquivOfQuasiIso ((LeftModule.coneHomotopy ψ₁ ψ₂ w hw hdeg).app c)
    (LeftModule.coneHomotopy_quasiIso ψ₁ ψ₂ w hw hdeg c) h q

/-- Bigraded equivalence for `LeftModule.coneOctahedron`. -/
def leftModuleConeOctahedronHdegEquiv {A N M : C.LeftModule} (ψ : A.Hom N) (φ : N.Hom M)
    (c : C.Obj) (h q : ℤ) :
    ((LeftModule.cone (LeftModule.conePush ψ φ)).obj c).Hdeg h q ≃ₗ[k]
      ((LeftModule.cone φ).obj c).Hdeg h q :=
  hdegEquivOfQuasiIso ((LeftModule.coneOctahedron ψ φ).app c)
    (LeftModule.coneOctahedron_quasiIso ψ φ c) h q

/-- Octahedral characterization of `LeftModule.conePush`: for any composable maps `ψ : A → N`
and `φ : N → M`, `conePush ψ φ` is a quasi-isomorphism at `c` if and only if `φ` is a
quasi-isomorphism at `c`. -/
theorem leftModuleConePush_quasiIso_iff {A N M : C.LeftModule} (ψ : A.Hom N) (φ : N.Hom M)
    (c : C.Obj) :
    ((LeftModule.conePush ψ φ).app c).QuasiIso ↔ (φ.app c).QuasiIso :=
  gcomplexConeComparison_quasiIso_iff_of_octahedron (ψ.app c) ((φ.comp ψ).app c) (φ.app c)
    (fun _ => rfl)

/-- Octahedral acyclicity transfer (first factor acyclic): if `cone ψ` is acyclic at `c`, then
`cone (φ ∘ ψ)` is acyclic at `c` if and only if `cone φ` is acyclic at `c`. -/
theorem leftModuleCone_comp_acyclic_iff_of_first {A N M : C.LeftModule}
    (ψ : A.Hom N) (φ : N.Hom M) (c : C.Obj) (hψ : ((LeftModule.cone ψ).obj c).Acyclic) :
    ((LeftModule.cone (φ.comp ψ)).obj c).Acyclic ↔ ((LeftModule.cone φ).obj c).Acyclic :=
  (acyclic_iff_of_quasiIso
      (GComplex.coneIncl_quasiIso_of_acyclic ((LeftModule.conePush ψ φ).app c) hψ)).trans
    (acyclic_iff_of_quasiIso (LeftModule.coneOctahedron_quasiIso ψ φ c))

/-- Octahedral acyclicity transfer (second factor acyclic): if `cone φ` is acyclic at `c`, then
`cone ψ` is acyclic at `c` if and only if `cone (φ ∘ ψ)` is acyclic at `c`. -/
theorem leftModuleCone_comp_acyclic_iff_of_second {A N M : C.LeftModule}
    (ψ : A.Hom N) (φ : N.Hom M) (c : C.Obj) (hφ : ((LeftModule.cone φ).obj c).Acyclic) :
    ((LeftModule.cone ψ).obj c).Acyclic ↔ ((LeftModule.cone (φ.comp ψ)).obj c).Acyclic :=
  acyclic_iff_of_quasiIso
    ((leftModuleConePush_quasiIso_iff ψ φ c).mpr ((quasiIso_iff_acyclic_cone (φ.app c)).mpr hφ))

/-- Reflexivity of `DGFunctor.CommonDiagonal`. -/
def commonDiagonalRefl {D : DGCat k} (F : DGFunctor C D) : F.CommonDiagonal F where
  model := F.restrictedDiagonal
  unit := F.diagonalMap
  first := Bimodule.Hom.id F.restrictedDiagonal
  second := Bimodule.Hom.id F.restrictedDiagonal
  first_comm _ _ _ := rfl
  second_comm _ _ _ := rfl
  first_quasiIso a b := quasiIso_id (F.restrictedDiagonal.obj a b)
  second_quasiIso a b := quasiIso_id (F.restrictedDiagonal.obj a b)

/-- Symmetry of `DGFunctor.CommonDiagonal`. -/
def commonDiagonalSymm {D E : DGCat k} {F : DGFunctor C D} {G : DGFunctor C E}
    (P : F.CommonDiagonal G) : G.CommonDiagonal F where
  model := P.model
  unit := P.unit
  first := P.second
  second := P.first
  first_comm := P.second_comm
  second_comm := P.first_comm
  first_quasiIso := P.second_quasiIso
  second_quasiIso := P.first_quasiIso

/-- Reflexivity of `DGFunctor.CommonSewing`. -/
def commonSewingRefl {D : DGCat k} (F : DGFunctor C D) : F.CommonSewing F where
  toCommonDiagonal := commonDiagonalRefl F
  graph := Bimodule.ofFunctor F
  firstGraph := Bimodule.Hom.id (Bimodule.ofFunctor F)
  secondGraph := Bimodule.Hom.id (Bimodule.ofFunctor F)
  firstGraph_quasiIso a d := quasiIso_id ((Bimodule.ofFunctor F).obj a d)
  secondGraph_quasiIso a d := quasiIso_id ((Bimodule.ofFunctor F).obj a d)
  firstRestriction := Bimodule.Hom.id F.restrictedDiagonal
  secondRestriction := Bimodule.Hom.id F.restrictedDiagonal
  first_agrees _ _ _ := rfl
  second_agrees _ _ _ := rfl

/-- Symmetry of `DGFunctor.CommonSewing`. -/
def commonSewingSymm {D : DGCat k} {F G : DGFunctor C D}
    (P : F.CommonSewing G) : G.CommonSewing F where
  toCommonDiagonal := commonDiagonalSymm P.toCommonDiagonal
  graph := P.graph
  firstGraph := P.secondGraph
  secondGraph := P.firstGraph
  firstGraph_quasiIso := P.secondGraph_quasiIso
  secondGraph_quasiIso := P.firstGraph_quasiIso
  firstRestriction := P.secondRestriction
  secondRestriction := P.firstRestriction
  first_agrees := P.second_agrees
  second_agrees := P.first_agrees

/-- Bigraded equivalence on restricted diagonals induced by a `CommonDiagonal` cospan. -/
def commonDiagonalRestrictedHdegEquiv {D E : DGCat k} {F : DGFunctor C D} {G : DGFunctor C E}
    (P : F.CommonDiagonal G) (a b : C.Obj) (h q : ℤ) :
    (F.restrictedDiagonal.obj a b).Hdeg h q ≃ₗ[k] (G.restrictedDiagonal.obj a b).Hdeg h q :=
  (hdegEquivOfQuasiIso (P.first.app a b) (P.first_quasiIso a b) h q).trans
    (hdegEquivOfQuasiIso (P.second.app a b) (P.second_quasiIso a b) h q).symm

/-- A `CommonDiagonal` cospan preserves and reflects quasi-fully-faithfulness over any ring `k`. -/
theorem commonDiagonal_isQuasiFullyFaithful_iff {D E : DGCat k}
    {F : DGFunctor C D} {G : DGFunctor C E} (P : F.CommonDiagonal G) :
    F.IsQuasiFullyFaithful ↔ G.IsQuasiFullyFaithful := by
  have hF (a b : C.Obj) : (F.map a b).QuasiIso ↔ (P.unit.app a b).QuasiIso := by
    have hcomp : ∀ x, ((P.first.app a b).comp (F.map a b)).f x = (P.unit.app a b).f x :=
      P.first_comm a b
    exact ⟨fun hf => (quasiIso_congr hcomp).mp (quasiIso_comp hf (P.first_quasiIso a b)),
      fun hu => quasiIso_of_comp_right ((quasiIso_congr hcomp).mpr hu) (P.first_quasiIso a b)⟩
  have hG (a b : C.Obj) : (G.map a b).QuasiIso ↔ (P.unit.app a b).QuasiIso := by
    have hcomp : ∀ x, ((P.second.app a b).comp (G.map a b)).f x = (P.unit.app a b).f x :=
      P.second_comm a b
    exact ⟨fun hg => (quasiIso_congr hcomp).mp (quasiIso_comp hg (P.second_quasiIso a b)),
      fun hu => quasiIso_of_comp_right ((quasiIso_congr hcomp).mpr hu) (P.second_quasiIso a b)⟩
  exact forall₂_congr fun a b => (hF a b).trans (hG a b).symm

/-- Left cofiber comparison map `F.leftCofiber a → cone (P.unit.left a)` induced by a
`CommonDiagonal`. -/
def commonDiagonalLeftCofiberMap {D E : DGCat k} {F : DGFunctor C D} {G : DGFunctor C E}
    (P : F.CommonDiagonal G) (a : C.Obj) :
    (F.leftCofiber a).Hom (LeftModule.cone (P.unit.left a)) :=
  LeftModule.coneComparison (F.yonedaMap a) (P.unit.left a)
    ((Bimodule.Hom.id (Bimodule.diagonal C)).left a) (P.first.left a) (P.first_comm a)

/-- `commonDiagonalLeftCofiberMap` is an objectwise quasi-isomorphism. -/
theorem commonDiagonalLeftCofiberMap_quasiIso {D E : DGCat k} {F : DGFunctor C D}
    {G : DGFunctor C E} (P : F.CommonDiagonal G) (a b : C.Obj) :
    ((commonDiagonalLeftCofiberMap P a).app b).QuasiIso :=
  GComplex.coneComparison_quasiIso (F.yonedaMap a |>.app b) (P.unit.left a |>.app b)
    (GComplex.Hom.id _) (P.first.app a b) (P.first_comm a b)
    (quasiIso_id _) (P.first_quasiIso a b)

/-- Right cofiber comparison map `F.rightCofiber a → cone (P.unit.right a)` induced by a
`CommonDiagonal`. -/
def commonDiagonalRightCofiberMap {D E : DGCat k} {F : DGFunctor C D} {G : DGFunctor C E}
    (P : F.CommonDiagonal G) (a : C.Obj) :
    (F.rightCofiber a).Hom (RightModule.cone (P.unit.right a)) :=
  RightModule.coneComparison (F.coyonedaMap a) (P.unit.right a)
    ((Bimodule.Hom.id (Bimodule.diagonal C)).right a) (P.first.right a)
    (fun b => P.first_comm b a)

/-- `commonDiagonalRightCofiberMap` is an objectwise quasi-isomorphism. -/
theorem commonDiagonalRightCofiberMap_quasiIso {D E : DGCat k} {F : DGFunctor C D}
    {G : DGFunctor C E} (P : F.CommonDiagonal G) (a b : C.Obj) :
    ((commonDiagonalRightCofiberMap P a).app b).QuasiIso :=
  GComplex.coneComparison_quasiIso (F.coyonedaMap a |>.app b) (P.unit.right a |>.app b)
    (GComplex.Hom.id _) (P.first.app b a) (P.first_comm b a)
    (quasiIso_id _) (P.first_quasiIso b a)

/-- Bigraded equivalence of left cofibers induced by a `CommonDiagonal`. -/
def commonDiagonalLeftCofiberHdegEquiv {D E : DGCat k} {F : DGFunctor C D} {G : DGFunctor C E}
    (P : F.CommonDiagonal G) (a b : C.Obj) (h q : ℤ) :
    ((F.leftCofiber a).obj b).Hdeg h q ≃ₗ[k] ((G.leftCofiber a).obj b).Hdeg h q :=
  (hdegEquivOfQuasiIso ((commonDiagonalLeftCofiberMap P a).app b)
      (commonDiagonalLeftCofiberMap_quasiIso P a b) h q).trans
    (hdegEquivOfQuasiIso ((commonDiagonalLeftCofiberMap (commonDiagonalSymm P) a).app b)
      (commonDiagonalLeftCofiberMap_quasiIso (commonDiagonalSymm P) a b) h q).symm

/-- Bigraded equivalence of right cofibers induced by a `CommonDiagonal`. -/
def commonDiagonalRightCofiberHdegEquiv {D E : DGCat k} {F : DGFunctor C D} {G : DGFunctor C E}
    (P : F.CommonDiagonal G) (a b : C.Obj) (h q : ℤ) :
    ((F.rightCofiber a).obj b).Hdeg h q ≃ₗ[k] ((G.rightCofiber a).obj b).Hdeg h q :=
  (hdegEquivOfQuasiIso ((commonDiagonalRightCofiberMap P a).app b)
      (commonDiagonalRightCofiberMap_quasiIso P a b) h q).trans
    (hdegEquivOfQuasiIso ((commonDiagonalRightCofiberMap (commonDiagonalSymm P) a).app b)
      (commonDiagonalRightCofiberMap_quasiIso (commonDiagonalSymm P) a b) h q).symm

/-- Bigraded graph equivalence induced by a `CommonSewing`. -/
def commonSewingGraphHdegEquiv {D : DGCat k} {F G : DGFunctor C D}
    (P : F.CommonSewing G) (a : C.Obj) (d : D.Obj) (h q : ℤ) :
    ((Bimodule.ofFunctor F).obj a d).Hdeg h q ≃ₗ[k] ((Bimodule.ofFunctor G).obj a d).Hdeg h q :=
  (hdegEquivOfQuasiIso (P.firstGraph.app a d) (P.firstGraph_quasiIso a d) h q).trans
    (hdegEquivOfQuasiIso (P.secondGraph.app a d) (P.secondGraph_quasiIso a d) h q).symm

/-- Cross-leaf bridge (`CommonDiagonal` + `ConeOctahedron`): for composable dg functors
`F : C → D` and `Q : D → E`, the cone of the postcomposition map of left cofibers
`F.leftCofiber a → (F.comp Q).leftCofiber a` is quasi-isomorphic to the cone of
`(F.postcomposeDiagonal Q).left a` in every bidegree `(h, q)`. -/
def postcomposeLeftCofiberOctahedron {D E : DGCat k} (F : DGFunctor C D) (Q : DGFunctor D E)
    (a : C.Obj) :
    (LeftModule.cone (LeftModule.conePush (F.yonedaMap a)
        ((F.postcomposeDiagonal Q).left a))).Hom
      (LeftModule.cone ((F.postcomposeDiagonal Q).left a)) :=
  LeftModule.coneOctahedron (F.yonedaMap a) ((F.postcomposeDiagonal Q).left a)

/-- `postcomposeLeftCofiberOctahedron` is an objectwise quasi-isomorphism. -/
theorem postcomposeLeftCofiberOctahedron_quasiIso {D E : DGCat k} (F : DGFunctor C D)
    (Q : DGFunctor D E) (a b : C.Obj) :
    ((postcomposeLeftCofiberOctahedron F Q a).app b).QuasiIso :=
  LeftModule.coneOctahedron_quasiIso (F.yonedaMap a) ((F.postcomposeDiagonal Q).left a) b

/-- Octahedral criterion for postcomposition of left cofibers: `conePush` from `F.leftCofiber a`
to `(F.comp Q).leftCofiber a` is a quasi-isomorphism at `b` if and only if
`Q.map (F.obj a) (F.obj b)` is a quasi-isomorphism. -/
theorem postcomposeLeftCofiberPush_quasiIso_iff {D E : DGCat k} (F : DGFunctor C D)
    (Q : DGFunctor D E) (a b : C.Obj) :
    ((LeftModule.conePush (F.yonedaMap a)
        ((F.postcomposeDiagonal Q).left a)).app b).QuasiIso ↔
      (Q.map (F.obj a) (F.obj b)).QuasiIso :=
  leftModuleConePush_quasiIso_iff (F.yonedaMap a) ((F.postcomposeDiagonal Q).left a) b

/-- For a strict square `F.comp U = T.comp F'` of dg functors, `DGFunctor.graphMap` supplies a
strict bimodule map comparing `Bimodule.ofFunctor F` to the target-restricted composite graph.
When `F` and `G` share a common quasi-fully faithful postcomposition, `CommonDiagonal.ofPostcompEq`
transfers quasi-fully-faithfulness simultaneously across both functors. -/
theorem commonDiagonal_ofPostcompEq_qff_iff {D E T : DGCat k}
    {F : DGFunctor C D} {G : DGFunctor C E} (Q : DGFunctor D T) (R : DGFunctor E T)
    (hQ : Q.IsQuasiFullyFaithful) (hR : R.IsQuasiFullyFaithful) (e : F.comp Q = G.comp R) :
    F.IsQuasiFullyFaithful ↔ G.IsQuasiFullyFaithful :=
  commonDiagonal_isQuasiFullyFaithful_iff (DGFunctor.CommonDiagonal.ofPostcompEq Q R hQ hR e)

/-- Evaluating `DGFunctor.graphMap` yields a bimodule morphism into the target-restricted
composite functor bimodule, usable as a strict comparison input. -/
def graphMapComparison {D C' D' : DGCat k} {F : DGFunctor C D} {F' : DGFunctor C' D'}
    (T : DGFunctor C C') (U : DGFunctor D D') (h : F.comp U = T.comp F') :
    (Bimodule.ofFunctor F).Hom ((Bimodule.ofFunctor (T.comp F')).restrictTarget U) :=
  DGFunctor.graphMap T U h

end ConeRingLevel

section ConeFieldLevel

variable {k : Type} [Field k] {C D E : DGCat k}

/-- Testing `LeftModule.coneOctahedron` with any right module `M` over a field gives a
quasi-isomorphism and bigraded equivalence on derived bar tensors. -/
theorem barTensor_coneOctahedron_quasiIso (M : C.RightModule) {A N L : C.LeftModule}
    (ψ : A.Hom N) (φ : N.Hom L) :
    (barMap M (LeftModule.coneOctahedron ψ φ)).QuasiIso :=
  barMap_quasiIso M (LeftModule.coneOctahedron ψ φ) (LeftModule.coneOctahedron_quasiIso ψ φ)

/-- Bigraded equivalence obtained by testing `LeftModule.coneOctahedron` with `M`. -/
def barTensorConeOctahedronHdegEquiv (M : C.RightModule) {A N L : C.LeftModule}
    (ψ : A.Hom N) (φ : N.Hom L) (h q : ℤ) :
    (barTensor M (LeftModule.cone (LeftModule.conePush ψ φ))).Hdeg h q ≃ₗ[k]
      (barTensor M (LeftModule.cone φ)).Hdeg h q :=
  hdegEquivOfQuasiIso (barMap M (LeftModule.coneOctahedron ψ φ))
    (barTensor_coneOctahedron_quasiIso M ψ φ) h q

/-- Testing `LeftModule.coneSwap` with any right module `M` gives a bigraded equivalence. -/
def barTensorConeSwapHdegEquiv (M : C.RightModule) {A B L : C.LeftModule}
    (ψ : A.Hom L) (ψ' : B.Hom L) (h q : ℤ) :
    (barTensor M (LeftModule.cone ((LeftModule.coneIncl ψ).comp ψ'))).Hdeg h q ≃ₗ[k]
      (barTensor M (LeftModule.cone ((LeftModule.coneIncl ψ').comp ψ))).Hdeg h q :=
  hdegEquivOfQuasiIso (barMap M (LeftModule.coneSwap ψ ψ'))
    (barMap_quasiIso M (LeftModule.coneSwap ψ ψ') (LeftModule.coneSwap_quasiIso ψ ψ')) h q

/-- Testing `LeftModule.coneHomotopy` with any right module `M` gives a bigraded equivalence. -/
def barTensorConeHomotopyHdegEquiv (M : C.RightModule) {N : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ₁ ψ₂ : ((C.yoneda X).bishift a b).Hom N) (w : (N.obj X).V)
    (hw : (N.obj X).d w = ψ₂.unitImage - ψ₁.unitImage) (hdeg : w ∈ (N.obj X).deg (a - 1) b)
    (h q : ℤ) :
    (barTensor M (LeftModule.cone ψ₁)).Hdeg h q ≃ₗ[k]
      (barTensor M (LeftModule.cone ψ₂)).Hdeg h q :=
  hdegEquivOfQuasiIso (barMap M (LeftModule.coneHomotopy ψ₁ ψ₂ w hw hdeg))
    (barMap_quasiIso M _ (LeftModule.coneHomotopy_quasiIso ψ₁ ψ₂ w hw hdeg)) h q

/-- Arbitrary-bound transfer (`HasRelativeBound n` for any `n : ℤ`) on left cofibers along a
`CommonDiagonal` (generalizing the `n = 1` half of `CommonDiagonal.strict_iff`). -/
theorem commonDiagonal_leftCofiber_hasRelativeBound_iff {F : DGFunctor C D} {G : DGFunctor C E}
    (P : F.CommonDiagonal G) (a : C.Obj) (n : ℤ) :
    (F.leftCofiber a).HasRelativeBound n ↔ (G.leftCofiber a).HasRelativeBound n :=
  (LeftModule.HasRelativeBound.of_quasiIso (commonDiagonalLeftCofiberMap P a)
      (commonDiagonalLeftCofiberMap_quasiIso P a) n).trans
    (LeftModule.HasRelativeBound.of_quasiIso (commonDiagonalLeftCofiberMap (commonDiagonalSymm P) a)
      (commonDiagonalLeftCofiberMap_quasiIso (commonDiagonalSymm P) a) n).symm

/-- Arbitrary-bound transfer (`HasRelativeBound n` for any `n : ℤ`) on right cofibers along a
`CommonDiagonal` (generalizing the `n = 1` half of `CommonDiagonal.strict_iff`). -/
theorem commonDiagonal_rightCofiber_hasRelativeBound_iff {F : DGFunctor C D} {G : DGFunctor C E}
    (P : F.CommonDiagonal G) (a : C.Obj) (n : ℤ) :
    (F.rightCofiber a).HasRelativeBound n ↔ (G.rightCofiber a).HasRelativeBound n := by
  have transfer {M N : C.RightModule} (v : M.Hom N) (hv : ∀ b, (v.app b).QuasiIso) :
      M.HasRelativeBound n ↔ N.HasRelativeBound n :=
    ⟨fun h L hL => GComplex.CohGE.of_surjective _ (barMapRight_quasiIso v L hv).2 (h L hL),
     fun h L hL => GComplex.CohGE.of_injective _ (barMapRight_quasiIso v L hv).1 (h L hL)⟩
  exact (transfer (commonDiagonalRightCofiberMap P a)
      (commonDiagonalRightCofiberMap_quasiIso P a)).trans
    (transfer (commonDiagonalRightCofiberMap (commonDiagonalSymm P) a)
      (commonDiagonalRightCofiberMap_quasiIso (commonDiagonalSymm P) a)).symm

/-- Cross-leaf bridge (`CommonDiagonal` + `DerivedChangeOfRings`): a `CommonSewing F G`
induces a bigraded equivalence between derived induced modules `F.induceLeft X` and
`G.induceLeft X` at every target object `d`. -/
def commonSewingInduceLeftHdegEquiv {F G : DGFunctor C D} (P : F.CommonSewing G)
    (X : C.LeftModule) (d : D.Obj) (h q : ℤ) :
    ((F.induceLeft X).obj d).Hdeg h q ≃ₗ[k] ((G.induceLeft X).obj d).Hdeg h q :=
  let f₁ := barMapRight (P.firstGraph.right d) X
  let f₂ := barMapRight (P.secondGraph.right d) X
  (hdegEquivOfQuasiIso f₁ (barMapRight_quasiIso _ X fun a => P.firstGraph_quasiIso a d) h q).trans
    (hdegEquivOfQuasiIso f₂
      (barMapRight_quasiIso _ X fun a => P.secondGraph_quasiIso a d) h q).symm

/-- Cross-leaf bridge (`CommonDiagonal` + `DerivedChangeOfRings`): a `CommonSewing F G`
identifies the tested derived inductions `barTensor M (F.induceLeft X)` and
`barTensor M (G.induceLeft X)` in every bidegree `(h, q)`. -/
def commonSewingTestedInductionHdegEquiv {F G : DGFunctor C D} (P : F.CommonSewing G)
    (M : D.RightModule) (X : C.LeftModule) (h q : ℤ) :
    (barTensor M (F.induceLeft X)).Hdeg h q ≃ₗ[k] (barTensor M (G.induceLeft X)).Hdeg h q :=
  let u₁ := barMap M (P.firstGraph.tensorLeft X)
  let u₂ := barMap M (P.secondGraph.tensorLeft X)
  have hu₁ : u₁.QuasiIso := barMap_quasiIso M (P.firstGraph.tensorLeft X) fun d =>
    barMapRight_quasiIso (P.firstGraph.right d) X fun a => P.firstGraph_quasiIso a d
  have hu₂ : u₂.QuasiIso := barMap_quasiIso M (P.secondGraph.tensorLeft X) fun d =>
    barMapRight_quasiIso (P.secondGraph.right d) X fun a => P.secondGraph_quasiIso a d
  (hdegEquivOfQuasiIso u₁ hu₁ h q).trans (hdegEquivOfQuasiIso u₂ hu₂ h q).symm

/-- Cross-leaf bridge (`CommonDiagonal` + `DerivedChangeOfRings`): a `CommonSewing F G`
identifies the restricted-test bars `barTensor (F.restrictRight M) X` and
`barTensor (G.restrictRight M) X` in every bidegree `(h, q)` by chaining
`derivedChangeOfRingsHdegEquiv` with `commonSewingTestedInductionHdegEquiv`. -/
def commonSewingRestrictedBarHdegEquiv {F G : DGFunctor C D} (P : F.CommonSewing G)
    (M : D.RightModule) (X : C.LeftModule) (h q : ℤ) :
    (barTensor (F.restrictRight M) X).Hdeg h q ≃ₗ[k]
      (barTensor (G.restrictRight M) X).Hdeg h q :=
  (derivedChangeOfRingsHdegEquiv F M X h q).symm.trans
    ((commonSewingTestedInductionHdegEquiv P M X h q).trans
      (derivedChangeOfRingsHdegEquiv G M X h q))

/-- Bundled Section 2 package uniting `CommonDiagonal`, `ConeExchange`, and `ConeOctahedron`
for a pair of dg functors sharing a common sewing model. -/
structure ConeOctahedronCommonDiagonalPackage (F G : DGFunctor C D) where
  /-- The underlying common sewing model (extending `CommonDiagonal`). -/
  sewing : F.CommonSewing G
  /-- Strictness transfer across the common diagonal. -/
  strict_iff : F.IsStrict ↔ G.IsStrict
  /-- Quasi-fully-faithfulness transfer across the common diagonal. -/
  qff_iff : F.IsQuasiFullyFaithful ↔ G.IsQuasiFullyFaithful
  /-- Arbitrary-bound transfer on left cofibers. -/
  leftBound_iff : ∀ a n, (F.leftCofiber a).HasRelativeBound n ↔ (G.leftCofiber a).HasRelativeBound n
  /-- Arbitrary-bound transfer on right cofibers. -/
  rightBound_iff : ∀ a n,
    (F.rightCofiber a).HasRelativeBound n ↔ (G.rightCofiber a).HasRelativeBound n

/-- Canonical constructor for `ConeOctahedronCommonDiagonalPackage` from any `CommonSewing`. -/
def mkConeOctahedronCommonDiagonalPackage {F G : DGFunctor C D}
    (S : F.CommonSewing G) : ConeOctahedronCommonDiagonalPackage F G where
  sewing := S
  strict_iff := S.toCommonDiagonal.strict_iff
  qff_iff := commonDiagonal_isQuasiFullyFaithful_iff S.toCommonDiagonal
  leftBound_iff := commonDiagonal_leftCofiber_hasRelativeBound_iff S.toCommonDiagonal
  rightBound_iff := commonDiagonal_rightCofiber_hasRelativeBound_iff S.toCommonDiagonal

/-- Constructor from a quasi-fully faithful postcomposition equality `F.comp Q = G.comp Q`. -/
def mkConeOctahedronCommonDiagonalPackageOfPostcomp {F G : DGFunctor C D}
    (Q : DGFunctor D E) (hQ : Q.IsQuasiFullyFaithful) (e : F.comp Q = G.comp Q) :
    ConeOctahedronCommonDiagonalPackage F G :=
  mkConeOctahedronCommonDiagonalPackage (DGFunctor.CommonSewing.ofPostcompEq Q hQ e)

namespace ConeOctahedronCommonDiagonalPackage

variable {F G : DGFunctor C D}

/-- Simultaneous transfer of `Acyclic` and `CohGE n` across derived induction and restriction for
both functors in `ConeOctahedronCommonDiagonalPackage`. -/
theorem transfer_induction_and_restriction (P : ConeOctahedronCommonDiagonalPackage F G)
    (M : D.RightModule) (X : C.LeftModule) (n : ℤ) :
    ((barTensor M (F.induceLeft X)).Acyclic ↔ (barTensor M (G.induceLeft X)).Acyclic) ∧
    ((barTensor (F.restrictRight M) X).Acyclic ↔ (barTensor (G.restrictRight M) X).Acyclic) ∧
    ((barTensor M (F.induceLeft X)).CohGE n ↔ (barTensor M (G.induceLeft X)).CohGE n) ∧
    ((barTensor (F.restrictRight M) X).CohGE n ↔ (barTensor (G.restrictRight M) X).CohGE n) := by
  let u₁ := barMap M (P.sewing.firstGraph.tensorLeft X)
  let u₂ := barMap M (P.sewing.secondGraph.tensorLeft X)
  have hu₁ : u₁.QuasiIso := barMap_quasiIso M (P.sewing.firstGraph.tensorLeft X) fun d =>
    barMapRight_quasiIso (P.sewing.firstGraph.right d) X fun a => P.sewing.firstGraph_quasiIso a d
  have hu₂ : u₂.QuasiIso := barMap_quasiIso M (P.sewing.secondGraph.tensorLeft X) fun d =>
    barMapRight_quasiIso (P.sewing.secondGraph.right d) X fun a => P.sewing.secondGraph_quasiIso a d
  have hIndA : (barTensor M (F.induceLeft X)).Acyclic ↔ (barTensor M (G.induceLeft X)).Acyclic :=
    (acyclic_iff_of_quasiIso hu₁).trans (acyclic_iff_of_quasiIso hu₂).symm
  have hIndC : (barTensor M (F.induceLeft X)).CohGE n ↔ (barTensor M (G.induceLeft X)).CohGE n :=
    (cohGE_iff_of_quasiIso hu₁ n).trans (cohGE_iff_of_quasiIso hu₂ n).symm
  exact ⟨hIndA,
    (derivedChangeOfRings_acyclic_iff F M X).symm.trans
      (hIndA.trans (derivedChangeOfRings_acyclic_iff G M X)),
    hIndC,
    (F.derivedChangeOfRings_cohGE_iff M X n).symm.trans
      (hIndC.trans (G.derivedChangeOfRings_cohGE_iff M X n))⟩

end ConeOctahedronCommonDiagonalPackage

end ConeFieldLevel

end ConeOctahedronAndCommonDiagonal

/-! ## Section 3: Width counit, diagonal, cap map, and pairing duality -/

section WidthCounitDiagonalCapPairing

section WidthRingLevel

variable {k : Type} [CommRing k] {C D E : DGCat k}

/-- Bigraded equivalence induced by `DGFunctor.representableConeComparison` over any ring `k`. -/
def representableConeComparisonHdegEquiv (F : DGFunctor C D) (L : D.LeftModule)
    (b : D.Obj) (h q : ℤ) :
    (GComplex.cone (F.restrictedBarComparison (D.coyoneda b) L)).Hdeg h q ≃ₗ[k]
      ((F.relativeRemainder L 1).obj b).Hdeg h q :=
  hdegEquivOfQuasiIso (F.representableConeComparison L b)
    (F.representableConeComparison_quasiIso L b) h q

/-- Acyclicity equivalence for `DGFunctor.representableConeComparison`. -/
theorem representableConeComparison_acyclic_iff (F : DGFunctor C D) (L : D.LeftModule) (b : D.Obj) :
    (GComplex.cone (F.restrictedBarComparison (D.coyoneda b) L)).Acyclic ↔
      ((F.relativeRemainder L 1).obj b).Acyclic :=
  acyclic_iff_of_quasiIso (F.representableConeComparison_quasiIso L b)

/-- Over any commutative ring, `F.restrictedBarComparison (D.coyoneda b) L` is a quasi-isomorphism
if and only if `F.relativeAugApp L b` is a quasi-isomorphism. -/
theorem restrictedBarComparison_coyoneda_quasiIso_iff (F : DGFunctor C D) (L : D.LeftModule)
    (b : D.Obj) :
    (F.restrictedBarComparison (D.coyoneda b) L).QuasiIso ↔ (F.relativeAugApp L b).QuasiIso :=
  (quasiIso_iff_acyclic_cone _).trans
    ((representableConeComparison_acyclic_iff F L b).trans
      (quasiIso_iff_acyclic_cone (F.relativeAugApp L b)).symm)

/-- The width cofiber `(F.widthCofiber P).obj a d` is acyclic if and only if the width counit
component `(F.widthCounit P).app a d` is a quasi-isomorphism. -/
theorem widthCofiber_acyclic_iff_counit_quasiIso (F : DGFunctor C D) (P : Bimodule E D)
    (a : E.Obj) (d : D.Obj) :
    ((F.widthCofiber P).obj a d).Acyclic ↔ ((F.widthCounit P).app a d).QuasiIso :=
  (quasiIso_iff_acyclic_cone ((F.widthCounit P).app a d)).symm

end WidthRingLevel

section WidthFieldLevel

variable {k : Type} [Field k] {C D E : DGCat k}

/-- For a quasi-fully faithful functor `J`, every bidegree `(h, q)` of `(J.widthCofiber P).obj t
(J.obj a)` vanishes, and similarly for the diagonal evaluated at `(J.obj a, b)`. -/
theorem widthCofiber_hdeg_eq_bot_at_image (J : DGFunctor C D) (hJ : J.IsQuasiFullyFaithful)
    (P : Bimodule E D) (t : E.Obj) (a : C.Obj) (b : D.Obj) (h q : ℤ) :
    ((J.widthCofiber P).obj t (J.obj a)).Hdeg h q = ⊥ ∧
    ((J.widthCofiber (Bimodule.diagonal D)).obj (J.obj a) b).Hdeg h q = ⊥ :=
  ⟨hdeg_eq_bot_of_acyclic (J.widthCofiber_acyclic_at_image hJ P t a) h q,
   hdeg_eq_bot_of_acyclic (J.widthDiagonal_acyclic_from_image hJ a b) h q⟩

/-- For nested full subcategories `P ≤ Q`, the width diagonal cofiber vanishes in every bidegree
`(h, q)` whenever either endpoint lies in the smaller stage `P`. -/
theorem fullSubcategoryMap_diagonal_hdeg_eq_bot {P Q : D.Obj → Prop} (hpq : ∀ b, P b → Q b)
    (a : (D.fullSubcategory P).Obj) (b : (D.fullSubcategory Q).Obj) (h q : ℤ) :
    let F := fullSubcategoryMap hpq
    let K := F.widthCofiber (Bimodule.diagonal (D.fullSubcategory Q))
    (K.obj (F.obj a) b).Hdeg h q = ⊥ ∧ (K.obj b (F.obj a)).Hdeg h q = ⊥ :=
  let hboth := fullSubcategoryMap_diagonal_acyclic hpq a b
  ⟨hdeg_eq_bot_of_acyclic hboth.1 h q, hdeg_eq_bot_of_acyclic hboth.2 h q⟩

/-- Bigraded equivalence for `DGFunctor.widthInducedComparison`. -/
def widthInducedComparisonHdegEquiv (J : DGFunctor C D) (L : D.LeftModule)
    (b : D.Obj) (h q : ℤ) :
    (barTensor ((((Bimodule.diagonal D).restrictTarget J).tensor
        (Bimodule.ofFunctor J)).right b) L).Hdeg h q ≃ₗ[k]
      ((J.induceLeft (J.restrictLeft L)).obj b).Hdeg h q :=
  hdegEquivOfQuasiIso (J.widthInducedComparison L b) (J.widthInducedComparison_quasiIso L b) h q

/-- Bigraded equivalence for `DGFunctor.widthDiagonalCapComparison`. -/
def widthDiagonalCapComparisonHdegEquiv (J : DGFunctor C D) (L : D.LeftModule)
    (b : D.Obj) (h q : ℤ) :
    (barTensor ((J.widthCofiber (Bimodule.diagonal D)).right b) L).Hdeg h q ≃ₗ[k]
      ((J.relativeRemainder L 1).obj b).Hdeg h q :=
  hdegEquivOfQuasiIso (J.widthDiagonalCapComparison L b)
    (J.widthDiagonalCapComparison_quasiIso L b) h q

/-- Extracting objectwise quasi-isomorphism of the opaque natural map `DGFunctor.widthCapModule`
via co-Yoneda naturality (`leftModule_app_quasiIso_iff_barMap_coyoneda`) and
`DGFunctor.widthCapModule_test_quasiIso`. -/
theorem widthCapModule_app_quasiIso (J : DGFunctor C D) (L : D.LeftModule) (b : D.Obj) :
    ((J.widthCapModule L).app b).QuasiIso :=
  (leftModule_app_quasiIso_iff_barMap_coyoneda (J.widthCapModule L) b).mpr
    (J.widthCapModule_test_quasiIso L (D.coyoneda b))

/-- Objectwise bigraded equivalence induced by `DGFunctor.widthCapModule`. -/
def widthCapModuleAppHdegEquiv (J : DGFunctor C D) (L : D.LeftModule) (b : D.Obj) (h q : ℤ) :
    (((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L).obj b).Hdeg h q ≃ₗ[k]
      ((J.relativeRemainder L 1).obj b).Hdeg h q :=
  hdegEquivOfQuasiIso ((J.widthCapModule L).app b) (widthCapModule_app_quasiIso J L b) h q

/-- Bigraded equivalence obtained by pairing `DGFunctor.widthCapModule` with an arbitrary right
module `M`. -/
def widthCapModuleTestHdegEquiv (J : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)
    (h q : ℤ) :
    (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Hdeg h q ≃ₗ[k]
      (barTensor M (J.relativeRemainder L 1)).Hdeg h q :=
  hdegEquivOfQuasiIso (barMap M (J.widthCapModule L)) (J.widthCapModule_test_quasiIso L M) h q

/-- Acyclicity and `CohGE n` equivalence for `DGFunctor.widthCapModule` tested against `M`. -/
theorem widthCapModule_test_acyclic_and_cohGE_iff (J : DGFunctor C D) (M : D.RightModule)
    (L : D.LeftModule) (n : ℤ) :
    ((barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Acyclic ↔
      (barTensor M (J.relativeRemainder L 1)).Acyclic) ∧
    ((barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).CohGE n ↔
      (barTensor M (J.relativeRemainder L 1)).CohGE n) :=
  ⟨acyclic_iff_of_quasiIso (J.widthCapModule_test_quasiIso L M),
   cohGE_iff_of_quasiIso (J.widthCapModule_test_quasiIso L M) n⟩

/-- Cross-leaf bridge (`WidthCounit` + `WidthDiagonal` + `WidthCapMap`): at a representable test
`D.coyoneda b`, all four bigraded presentations of the cap cofiber coincide:
1. `(cone (J.restrictedBarComparison (D.coyoneda b) L)).Hdeg h q`,
2. `((J.relativeRemainder L 1).obj b).Hdeg h q`,
3. `(barTensor ((J.widthCofiber (diagonal D)).right b) L).Hdeg h q`,
4. `(barTensor (D.coyoneda b) ((J.widthCofiber (diagonal D)).tensorLeft L)).Hdeg h q`. -/
def representableWidthTriangleHdegEquiv (J : DGFunctor C D) (L : D.LeftModule)
    (b : D.Obj) (h q : ℤ) :
    (GComplex.cone (J.restrictedBarComparison (D.coyoneda b) L)).Hdeg h q ≃ₗ[k]
      (barTensor (D.coyoneda b)
        ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Hdeg h q :=
  (representableConeComparisonHdegEquiv J L b h q).trans
    ((widthDiagonalCapComparisonHdegEquiv J L b h q).symm.trans
      (hdegEquivOfQuasiIso
        (coyonedaAug ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L) b)
        (coyonedaAug_quasiIso _ b) h q).symm)

/-- Bigraded equivalence for the general bimodule pairing `Bimodule.Hom.pairedCofiber`. -/
def pairedCofiberHdegEquiv {P Q : Bimodule C D} (φ : Bimodule.Hom P Q)
    (M : D.RightModule) (L : C.LeftModule) (h q : ℤ) :
    (barTensor M (φ.cofiber.tensorLeft L)).Hdeg h q ≃ₗ[k]
      (GComplex.cone (barMap M (φ.tensorLeft L))).Hdeg h q :=
  hdegEquivOfQuasiIso (φ.pairedCofiber M L) (φ.pairedCofiber_quasiIso M L) h q

/-- Bigraded equivalence for `DGFunctor.widthPairedCone`. -/
def widthPairedConeHdegEquiv (J : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)
    (h q : ℤ) :
    (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Hdeg h q ≃ₗ[k]
      (GComplex.cone (barMap M ((J.widthCounit (Bimodule.diagonal D)).tensorLeft L))).Hdeg h q :=
  hdegEquivOfQuasiIso (J.widthPairedCone M L) (J.widthPairedCone_quasiIso M L) h q

/-- Cross-leaf bridge (`WidthPairing` + `WidthCapMap`): direct bigraded equivalence identifying
the paired diagonal counit cone with the tested relative remainder `barTensor M (relativeRemainder
L 1)`. -/
def widthPairedConeRemainderHdegEquiv (J : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)
    (h q : ℤ) :
    (GComplex.cone (barMap M ((J.widthCounit (Bimodule.diagonal D)).tensorLeft L))).Hdeg h q ≃ₗ[k]
      (barTensor M (J.relativeRemainder L 1)).Hdeg h q :=
  (widthPairedConeHdegEquiv J M L h q).symm.trans (widthCapModuleTestHdegEquiv J M L h q)

/-- Cross-leaf bridge (`WidthPairing` + `WidthCapMap` + `LeftBarCone`): direct bigraded
equivalence identifying the paired diagonal counit cone with `cone (barMap M (J.relativeAug L))`. -/
def widthPairedConeAugConeHdegEquiv (J : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)
    (h q : ℤ) :
    (GComplex.cone (barMap M ((J.widthCounit (Bimodule.diagonal D)).tensorLeft L))).Hdeg h q ≃ₗ[k]
      (GComplex.cone (barMap M (J.relativeAug L))).Hdeg h q :=
  (widthPairedConeRemainderHdegEquiv J M L h q).trans
    (hdegEquivOfQuasiIso (leftBarCone M (J.relativeAug L))
      (leftBarCone_quasiIso M (J.relativeAug L)) h q).symm

/-- Four-way acyclicity and quasi-isomorphism duality uniting `WidthCounit`, `WidthDiagonal`,
`WidthCapMap`, and `WidthPairing` for arbitrary right and left caps `M` and `L`. -/
theorem widthCounitPairing_four_way_iff (J : DGFunctor C D) (M : D.RightModule)
    (L : D.LeftModule) :
    ((barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Acyclic ↔
      (barMap M ((J.widthCounit (Bimodule.diagonal D)).tensorLeft L)).QuasiIso) ∧
    ((barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Acyclic ↔
      (barTensor M (J.relativeRemainder L 1)).Acyclic) ∧
    ((barTensor M (J.relativeRemainder L 1)).Acyclic ↔
      (barMap M (J.relativeAug L)).QuasiIso) ∧
    ((barMap M ((J.widthCounit (Bimodule.diagonal D)).tensorLeft L)).QuasiIso ↔
      (barMap M (J.relativeAug L)).QuasiIso) := by
  have h1 : (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Acyclic ↔
      (barMap M ((J.widthCounit (Bimodule.diagonal D)).tensorLeft L)).QuasiIso :=
    (acyclic_iff_of_quasiIso (J.widthPairedCone_quasiIso M L)).trans
      (quasiIso_iff_acyclic_cone _).symm
  have h2 : (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Acyclic ↔
      (barTensor M (J.relativeRemainder L 1)).Acyclic :=
    acyclic_iff_of_quasiIso (J.widthCapModule_test_quasiIso L M)
  have h3 : (barTensor M (J.relativeRemainder L 1)).Acyclic ↔
      (barMap M (J.relativeAug L)).QuasiIso :=
    (acyclic_iff_of_quasiIso (leftBarCone_quasiIso M (J.relativeAug L))).symm.trans
      (quasiIso_iff_acyclic_cone _).symm
  exact ⟨h1, h2, h3, h1.symm.trans (h2.trans h3)⟩

/-- Cross-leaf bridge (`WidthPairing` + `ConeOctahedron`): for composable bimodule maps
`φ : P → Q` and `ψ : Q → R`, the cone of `barMap M (conePush (φ.tensorLeft L) (ψ.tensorLeft L))`
computes `barTensor M (ψ.cofiber.tensorLeft L)` in every bidegree `(h, q)`. -/
def pairedCofiberOctahedronHdegEquiv {P Q R : Bimodule C D}
    (φ : Bimodule.Hom P Q) (ψ : Bimodule.Hom Q R)
    (M : D.RightModule) (L : C.LeftModule) (h q : ℤ) :
    (barTensor M (LeftModule.cone
        (LeftModule.conePush (φ.tensorLeft L) (ψ.tensorLeft L)))).Hdeg h q ≃ₗ[k]
      (barTensor M (ψ.cofiber.tensorLeft L)).Hdeg h q :=
  (barTensorConeOctahedronHdegEquiv M (φ.tensorLeft L) (ψ.tensorLeft L) h q).trans
    (hdegEquivOfQuasiIso (barMap M (ψ.tensorLeftCofiber L))
      (barMap_quasiIso M (ψ.tensorLeftCofiber L) (ψ.tensorLeftCofiber_quasiIso L)) h q).symm

/-- Bundled Section 3 package uniting `WidthCounit`, `WidthDiagonal`, `WidthCapMap`, and
`WidthPairing` for a dg functor `J : C → D` and caps `M`, `L`. -/
structure WidthCounitPairingDualityPackage (J : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) where
  /-- Natural cap-module comparison `(W ⊗ L) → relativeRemainder L 1`. -/
  capModule : ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L).Hom (J.relativeRemainder L 1)
  /-- Objectwise quasi-isomorphism of `capModule`. -/
  capModule_app_qi : ∀ b, (capModule.app b).QuasiIso
  /-- Tested quasi-isomorphism of `capModule` against `M`. -/
  capModule_test_qi : (barMap M capModule).QuasiIso
  /-- Paired cofiber equivalence `barTensor M (W ⊗ L) → cone (barMap M (ε ⊗ L))`. -/
  pairedCone : GComplex.Hom
    (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L))
    (GComplex.cone (barMap M ((J.widthCounit (Bimodule.diagonal D)).tensorLeft L)))
  /-- Quasi-isomorphism of `pairedCone`. -/
  pairedCone_qi : pairedCone.QuasiIso
  /-- Objectwise diagonal-cap comparison `barTensor (W.right b) L → remainder`. -/
  diagCap : ∀ b, GComplex.Hom
    (barTensor ((J.widthCofiber (Bimodule.diagonal D)).right b) L)
    ((J.relativeRemainder L 1).obj b)
  /-- Quasi-isomorphism of `diagCap` at every target object `b`. -/
  diagCap_qi : ∀ b, (diagCap b).QuasiIso

/-- Canonical constructor for `WidthCounitPairingDualityPackage`. -/
def mkWidthCounitPairingDualityPackage (J : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) :
    WidthCounitPairingDualityPackage J M L where
  capModule := J.widthCapModule L
  capModule_app_qi := widthCapModule_app_quasiIso J L
  capModule_test_qi := J.widthCapModule_test_quasiIso L M
  pairedCone := J.widthPairedCone M L
  pairedCone_qi := J.widthPairedCone_quasiIso M L
  diagCap := J.widthDiagonalCapComparison L
  diagCap_qi := J.widthDiagonalCapComparison_quasiIso L

namespace WidthCounitPairingDualityPackage

variable {J : DGFunctor C D} {M : D.RightModule} {L : D.LeftModule}

/-- Bigraded equivalence between the paired diagonal counit cone and the tested remainder. -/
def coneToRemainderHdegEquiv (P : WidthCounitPairingDualityPackage J M L) (h q : ℤ) :
    (GComplex.cone (barMap M ((J.widthCounit (Bimodule.diagonal D)).tensorLeft L))).Hdeg h q ≃ₗ[k]
      (barTensor M (J.relativeRemainder L 1)).Hdeg h q :=
  (hdegEquivOfQuasiIso P.pairedCone P.pairedCone_qi h q).symm.trans
    (hdegEquivOfQuasiIso (barMap M P.capModule) P.capModule_test_qi h q)

/-- Simultaneous `CohGE n` equivalence across all three tested complexes in
`WidthCounitPairingDualityPackage`. -/
theorem cohGE_three_way_iff (P : WidthCounitPairingDualityPackage J M L) (n : ℤ) :
    ((barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).CohGE n ↔
      (GComplex.cone (barMap M ((J.widthCounit (Bimodule.diagonal D)).tensorLeft L))).CohGE n) ∧
    ((barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).CohGE n ↔
      (barTensor M (J.relativeRemainder L 1)).CohGE n) ∧
    ((GComplex.cone (barMap M ((J.widthCounit (Bimodule.diagonal D)).tensorLeft L))).CohGE n ↔
      (GComplex.cone (barMap M (J.relativeAug L))).CohGE n) := by
  have h1 := cohGE_iff_of_quasiIso P.pairedCone_qi n
  have h2 := cohGE_iff_of_quasiIso P.capModule_test_qi n
  have h3 := cohGE_iff_of_quasiIso (leftBarCone_quasiIso M (J.relativeAug L)) n
  exact ⟨h1, h2, h1.symm.trans (h2.trans h3.symm)⟩

end WidthCounitPairingDualityPackage

end WidthFieldLevel

end WidthCounitDiagonalCapPairing

/-! ## Section 4: Width Kan sewing, quotient diagonal, localizing subcategory, and product bar -/

section WidthKanSewingLocalizingProductBar

variable {k : Type} [Field k] {C D E Q T : DGCat k}

/-! ### 4.1 Bigraded Kan sewing and change of sewing -/

/-- Bigraded upgrade of `DGFunctor.quotientSewing_zigzag`: pairing with the restricted quotient
diagonal agrees in every bidegree `(h, q)` with the Kan-extended sewing bar over `Q`. -/
def quotientSewingHdegEquiv (π : DGFunctor D Q) (M : D.RightModule) (L : D.LeftModule)
    (h q : ℤ) :
    (barTensor M (π.quotientDiagonal.tensorLeft L)).Hdeg h q ≃ₗ[k]
      (barTensor (π.induceRight M) (π.induceLeft L)).Hdeg h q :=
  let hz := π.quotientSewing_zigzag M L
  (hdegEquivOfQuasiIso (π.quotientDiagonalPairing M L) hz.1 h q).trans
    (hdegEquivOfQuasiIso (π.derivedChangeOfRings (π.induceRight M) L) hz.2 h q).symm

/-- Acyclicity and `CohGE n` invariance across Kan sewing over `Q`. -/
theorem quotientSewing_acyclic_and_cohGE_iff (π : DGFunctor D Q)
    (M : D.RightModule) (L : D.LeftModule) (n : ℤ) :
    ((barTensor M (π.quotientDiagonal.tensorLeft L)).Acyclic ↔
      (barTensor (π.induceRight M) (π.induceLeft L)).Acyclic) ∧
    ((barTensor M (π.quotientDiagonal.tensorLeft L)).CohGE n ↔
      (barTensor (π.induceRight M) (π.induceLeft L)).CohGE n) :=
  let hz := π.quotientSewing_zigzag M L
  ⟨(acyclic_iff_of_quasiIso hz.1).trans (acyclic_iff_of_quasiIso hz.2).symm,
   (cohGE_iff_of_quasiIso hz.1 n).trans (cohGE_iff_of_quasiIso hz.2 n).symm⟩

/-- Bigraded upgrade of `DGFunctor.testedEquiv` for any objectwise bimodule quasi-isomorphism. -/
def testedHdegEquiv {P S : Bimodule D D} (f : Bimodule.Hom P S)
    (hf : ∀ a b, (f.app a b).QuasiIso) (M : D.RightModule) (L : D.LeftModule) (h q : ℤ) :
    (barTensor M (P.tensorLeft L)).Hdeg h q ≃ₗ[k] (barTensor M (S.tensorLeft L)).Hdeg h q :=
  hdegEquivOfQuasiIso (barMap M (f.tensorLeft L))
    (barMap_quasiIso M (f.tensorLeft L) fun b =>
      barMapRight_quasiIso (f.right b) L fun a => hf a b) h q

/-- Bigraded upgrade of `DGFunctor.widthPairingQuotient`. -/
def widthPairingQuotientHdegEquiv (π : DGFunctor D Q) (M : D.RightModule) (L : D.LeftModule)
    (J : DGFunctor C D) (φ : (J.widthCofiber (Bimodule.diagonal D)).Hom π.quotientDiagonal)
    (hφ : ∀ a b, (φ.app a b).QuasiIso) (h q : ℤ) :
    (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Hdeg h q ≃ₗ[k]
      (barTensor (π.induceRight M) (π.induceLeft L)).Hdeg h q :=
  (testedHdegEquiv φ hφ M L h q).trans (quotientSewingHdegEquiv π M L h q)

/-- Bigraded upgrade of `DGFunctor.widthConeQuotient`. -/
def widthConeQuotientHdegEquiv (π : DGFunctor D Q) (M : D.RightModule) (L : D.LeftModule)
    (J : DGFunctor C D) (φ : (J.widthCofiber (Bimodule.diagonal D)).Hom π.quotientDiagonal)
    (hφ : ∀ a b, (φ.app a b).QuasiIso) (h q : ℤ) :
    (GComplex.cone (barMap M ((J.widthCounit (Bimodule.diagonal D)).tensorLeft L))).Hdeg h q ≃ₗ[k]
      (barTensor (π.induceRight M) (π.induceLeft L)).Hdeg h q :=
  (widthPairedConeHdegEquiv J M L h q).symm.trans
    (widthPairingQuotientHdegEquiv π M L J φ hφ h q)

/-- Bigraded upgrade of `DGFunctor.representableWidthConeQuotient`. -/
def representableWidthConeQuotientHdegEquiv (π : DGFunctor D Q) (L : D.LeftModule)
    (J : DGFunctor C D) (φ : (J.widthCofiber (Bimodule.diagonal D)).Hom π.quotientDiagonal)
    (hφ : ∀ a b, (φ.app a b).QuasiIso) (b : D.Obj) (h q : ℤ) :
    (GComplex.cone (J.restrictedBarComparison (D.coyoneda b) L)).Hdeg h q ≃ₗ[k]
      (barTensor (π.induceRight (D.coyoneda b)) (π.induceLeft L)).Hdeg h q :=
  (representableWidthTriangleHdegEquiv J L b h q).trans
    (widthPairingQuotientHdegEquiv π (D.coyoneda b) L J φ hφ h q)

/-- Cross-leaf bridge (`ChangeOfSewing` + `WidthKanSewing`): generalizing
`representableWidthConeQuotient` to an arbitrary right cap `M` via `changeOfSewingCofiber`. -/
def changeOfSewingQuotientEquiv (π : DGFunctor D Q) (M : D.RightModule) (L : D.LeftModule)
    (J : DGFunctor C D) (φ : (J.widthCofiber (Bimodule.diagonal D)).Hom π.quotientDiagonal)
    (hφ : ∀ a b, (φ.app a b).QuasiIso) :
    (GComplex.cone (J.restrictedBarComparison M L)).H ≃ₗ[k]
      (barTensor (π.induceRight M) (π.induceLeft L)).H :=
  (J.changeOfSewingCofiber M L).trans (π.widthPairingQuotient M L J φ hφ)

/-- Cross-leaf bridge (`ChangeOfSewing` + `WidthPairing` + `WidthCapMap`): five-way equivalence
characterizing when the actual change-of-sewing map `J.restrictedBarComparison M L` is a
quasi-isomorphism for arbitrary right and left caps `M` and `L`. -/
theorem changeOfSewing_restrictedBar_quasiIso_iff (J : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) :
    ((J.restrictedBarComparison M L).QuasiIso ↔
      (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Acyclic) ∧
    ((J.restrictedBarComparison M L).QuasiIso ↔
      (barTensor M (J.relativeRemainder L 1)).Acyclic) ∧
    ((J.restrictedBarComparison M L).QuasiIso ↔
      (barMap M (J.relativeAug L)).QuasiIso) ∧
    ((J.restrictedBarComparison M L).QuasiIso ↔
      (barMap M ((J.widthCounit (Bimodule.diagonal D)).tensorLeft L)).QuasiIso) := by
  have h0 : (J.restrictedBarComparison M L).QuasiIso ↔
      (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Acyclic :=
    (quasiIso_iff_acyclic_cone _).trans
      (acyclic_iff_of_linearEquiv (J.changeOfSewingCofiber M L))
  have h4 := widthCounitPairing_four_way_iff J M L
  exact ⟨h0, h0.trans h4.2.1, h0.trans (h4.2.1.trans h4.2.2.1), h0.trans h4.1⟩

/-- Bigraded equivalence induced by `DGFunctor.pushBarTensor` when `restrictedBarComparison` is a
quasi-isomorphism (`ChangeOfSewing`). -/
def pushBarHdegEquivOfRestricted (J : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)
    {N : C.RightModule} {A : C.LeftModule}
    (r : N.Hom (J.restrictRight M)) (l : A.Hom (J.restrictLeft L))
    (hr : ∀ c, (r.app c).QuasiIso) (hl : ∀ c, (l.app c).QuasiIso)
    (hj : (J.restrictedBarComparison M L).QuasiIso) (h q : ℤ) :
    (barTensor N A).Hdeg h q ≃ₗ[k] (barTensor M L).Hdeg h q :=
  hdegEquivOfQuasiIso (J.pushBarTensor r l)
    (J.pushBar_quasiIso_of_restricted M L r l hr hl hj) h q

/-- Acyclicity and `CohGE n` transfer along `DGFunctor.pushBarTensor` under the change-of-sewing
quasi-isomorphism criterion. -/
theorem pushBar_acyclic_and_cohGE_iff_of_restricted (J : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) {N : C.RightModule} {A : C.LeftModule}
    (r : N.Hom (J.restrictRight M)) (l : A.Hom (J.restrictLeft L))
    (hr : ∀ c, (r.app c).QuasiIso) (hl : ∀ c, (l.app c).QuasiIso)
    (hj : (J.restrictedBarComparison M L).QuasiIso) (n : ℤ) :
    ((barTensor N A).Acyclic ↔ (barTensor M L).Acyclic) ∧
    ((barTensor N A).CohGE n ↔ (barTensor M L).CohGE n) :=
  let hqi := J.pushBar_quasiIso_of_restricted M L r l hr hl hj
  ⟨acyclic_iff_of_quasiIso hqi, cohGE_iff_of_quasiIso hqi n⟩

/-! ### 4.2 Bigraded quotient diagonal, completed quotient sewing, and negative-degree classes -/

set_option maxHeartbeats 1500000 in
-- Comparing the four iterated bar module types unfolds both residual actions.
/-- Bigraded upgrade of `DGFunctor.widthQuotientDiagonalPairing`: identifies the paired width
diagonal cofiber with the paired restricted quotient diagonal in every bidegree `(h, q)`. -/
def widthQuotientDiagonalPairingHdegEquiv (J : DGFunctor C D) (π : DGFunctor D Q)
    (hJ : J.IsQuasiFullyFaithful)
    (kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic)
    (induced : ∀ a d, (J.relativeAugApp (π.leftCofiber a) d).QuasiIso)
    (M : D.RightModule) (L : D.LeftModule) (h q : ℤ) :
    (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Hdeg h q ≃ₗ[k]
      (barTensor M (π.quotientDiagonal.tensorLeft L)).Hdeg h q :=
  let W := J.widthCofiber (Bimodule.diagonal D)
  (testedHdegEquiv (leftUnitHom W) (leftUnitHom_quasiIso W) M L h q).symm.trans
    ((testedHdegEquiv (π.relativeDiagonalMap.tensor (Bimodule.Hom.id W))
        (J.quotientMap_tensor_width_quasiIso π hJ induced) M L h q).trans
      ((testedHdegEquiv ((Bimodule.Hom.id π.quotientDiagonal).tensor
          (J.widthCounit (Bimodule.diagonal D)).cofiberIncl)
        (J.quotient_tensor_widthIncl_quasiIso π kills) M L h q).symm.trans
        (testedHdegEquiv (rightUnitHom π.quotientDiagonal)
          (rightUnitHom_quasiIso _) M L h q)))

/-- Bigraded upgrade of `DGFunctor.widthPairingCompletedQuotient` for any quasi-fully faithful
completion `ι : Q → T`. -/
def widthPairingCompletedQuotientHdegEquiv (J : DGFunctor C D) (π : DGFunctor D Q)
    (ι : DGFunctor Q T) (hι : ι.IsQuasiFullyFaithful) (hJ : J.IsQuasiFullyFaithful)
    (kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic)
    (induced : ∀ a d, (J.relativeAugApp (π.leftCofiber a) d).QuasiIso)
    (M : D.RightModule) (L : D.LeftModule) (h q : ℤ) :
    (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Hdeg h q ≃ₗ[k]
      (barTensor ((π.comp ι).induceRight M) ((π.comp ι).induceLeft L)).Hdeg h q :=
  (widthQuotientDiagonalPairingHdegEquiv J π hJ kills induced M L h q).trans
    ((testedHdegEquiv (π.postcomposeDiagonal ι)
        (fun a b => hι (π.obj a) (π.obj b)) M L h q).trans
      (quotientSewingHdegEquiv (π.comp ι) M L h q))

/-- Bigraded comparison from the paired width diagonal cofiber to Kan sewing over `Q` under
Drinfeld's quotient hypotheses `(hJ, kills, induced)`. -/
def widthPairingQuotientKanHdegEquiv (J : DGFunctor C D) (π : DGFunctor D Q)
    (hJ : J.IsQuasiFullyFaithful)
    (kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic)
    (induced : ∀ a d, (J.relativeAugApp (π.leftCofiber a) d).QuasiIso)
    (M : D.RightModule) (L : D.LeftModule) (h q : ℤ) :
    (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Hdeg h q ≃ₗ[k]
      (barTensor (π.induceRight M) (π.induceLeft L)).Hdeg h q :=
  (widthQuotientDiagonalPairingHdegEquiv J π hJ kills induced M L h q).trans
    (quotientSewingHdegEquiv π M L h q)

/-- Cross-leaf bridge (`ChangeOfSewing` + `WidthQuotientDiagonal` + `WidthKanSewing`): under
Drinfeld's quotient hypotheses `(hJ, kills, induced)`, the actual change-of-sewing cofiber
`(cone (J.restrictedBarComparison M L)).H` is canonically isomorphic to both the Kan-extended
quotient bar and any quasi-fully faithful completion `(π.comp ι)`. -/
def changeOfSewingCompletedQuotientEquiv (J : DGFunctor C D) (π : DGFunctor D Q)
    (ι : DGFunctor Q T) (hι : ι.IsQuasiFullyFaithful) (hJ : J.IsQuasiFullyFaithful)
    (kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic)
    (induced : ∀ a d, (J.relativeAugApp (π.leftCofiber a) d).QuasiIso)
    (M : D.RightModule) (L : D.LeftModule) :
    (GComplex.cone (J.restrictedBarComparison M L)).H ≃ₗ[k]
      (barTensor ((π.comp ι).induceRight M) ((π.comp ι).induceLeft L)).H :=
  (J.changeOfSewingCofiber M L).trans
    (J.widthPairingCompletedQuotient π ι hι hJ kills induced M L)

/-- Cross-leaf bridge (`ChangeOfSewing` + `WidthQuotientDiagonal` + `WidthKanSewing`):
`J.restrictedBarComparison M L` is a quasi-isomorphism if and only if the Kan-extended quotient
bar `barTensor (π.induceRight M) (π.induceLeft L)` is acyclic. -/
theorem restrictedBarComparison_quasiIso_iff_quotient_acyclic (J : DGFunctor C D)
    (π : DGFunctor D Q) (hJ : J.IsQuasiFullyFaithful)
    (kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic)
    (induced : ∀ a d, (J.relativeAugApp (π.leftCofiber a) d).QuasiIso)
    (M : D.RightModule) (L : D.LeftModule) :
    (J.restrictedBarComparison M L).QuasiIso ↔
      (barTensor (π.induceRight M) (π.induceLeft L)).Acyclic := by
  have h1 := (changeOfSewing_restrictedBar_quasiIso_iff J M L).1
  have h2 := acyclic_iff_of_linearEquiv
    (J.widthQuotientDiagonalPairing π hJ kills induced M L)
  have h3 := (quotientSewing_acyclic_and_cohGE_iff π M L 0).1
  exact h1.trans (h2.trans h3)

/-- Cross-leaf bridge (`WidthQuotientDiagonal`): any closed degree-zero smaller-stage bar word
with nonzero homology and vanishing `widthCounit` produces a nonzero class of bidegree `(-1, q)`
in the quotient Hom complex `Q.Hom (π.obj a) (π.obj b)`. -/
theorem widthQuotientHom_negative_class (J : DGFunctor C D) (π : DGFunctor D Q)
    (hJ : J.IsQuasiFullyFaithful)
    (kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic)
    (induced : ∀ a d, (J.relativeAugApp (π.leftCofiber a) d).QuasiIso)
    (a b : D.Obj) (q : ℤ)
    (x : ((((Bimodule.diagonal D).restrictTarget J).tensor (Bimodule.ofFunctor J)).obj a b).V)
    (hx : ((((Bimodule.diagonal D).restrictTarget J).tensor
      (Bimodule.ofFunctor J)).obj a b).d x = 0)
    (deg : x ∈ ((((Bimodule.diagonal D).restrictTarget J).tensor
      (Bimodule.ofFunctor J)).obj a b).deg 0 q)
    (nonzero : ((((Bimodule.diagonal D).restrictTarget J).tensor
      (Bimodule.ofFunctor J)).obj a b).cls x hx ≠ 0)
    (zero : ((J.widthCounit (Bimodule.diagonal D)).app a b).f x = 0) :
    ∃ η : (Q.Hom (π.obj a) (π.obj b)).Hdeg (-1) q,
      (η : (Q.Hom (π.obj a) (π.obj b)).H) ≠ 0 := by
  obtain ⟨z, hzdeg, hz, hne⟩ :=
    J.widthCofiber_negative_class a b q x hx deg nonzero zero
  let W := J.widthCofiber (Bimodule.diagonal D)
  have hmem : (W.obj a b).cls z hz ∈ (W.obj a b).Hdeg (-1) q :=
    GComplex.cls_mem_Hdeg (W.obj a b) hz hzdeg
  let e := J.widthQuotientHomDegree π hJ kills induced a b (-1) q
  refine ⟨e ⟨(W.obj a b).cls z hz, hmem⟩, ?_⟩
  intro h0
  have he0 : e ⟨(W.obj a b).cls z hz, hmem⟩ = 0 := Subtype.ext h0
  have hsrc : (⟨(W.obj a b).cls z hz, hmem⟩ : (W.obj a b).Hdeg (-1) q) = 0 :=
    e.injective (he0.trans (map_zero e).symm)
  exact hne (congrArg Subtype.val hsrc)

/-- Contracting the identity of every old-object image `π.obj (J.obj c)` automatically supplies
the `kills` hypothesis of `WidthQuotientDiagonal`. -/
theorem kills_of_id_boundaries (J : DGFunctor C D) (π : DGFunctor D Q)
    (hcontract : ∀ c : C.Obj,
      ∃ u, (Q.Hom (π.obj (J.obj c)) (π.obj (J.obj c))).d u = Q.id (π.obj (J.obj c))) :
    ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic :=
  fun a c => DGFunctor.quotientHom_acyclic_of_id_boundary (π.obj (J.obj c)) (hcontract c) (π.obj a)

/-! ### 4.3 Drinfeld's localizing subcategory, cone closure, and sewing characterization -/

/-- Drinfeld's old-induced left dg-module predicate (`WidthLocalizing`): `L` is recovered by the
induction counit `J.relativeAugApp L b` at every target object `b`. -/
def IsOldInduced (J : DGFunctor C D) (L : D.LeftModule) : Prop :=
  ∀ b : D.Obj, (J.relativeAugApp L b).QuasiIso

/-- Bar-orthogonality characterization of `IsOldInduced` (Drinfeld, Proposition 1.4). -/
theorem isOldInduced_iff_bar_orthogonal (J : DGFunctor C D) (hJ : J.IsQuasiFullyFaithful)
    (L : D.LeftModule) :
    IsOldInduced J L ↔
      ∀ M : D.RightModule, (∀ c, (M.obj (J.obj c)).Acyclic) → (barTensor M L).Acyclic :=
  J.induced_iff_bar_orthogonal hJ L

/-- `IsOldInduced` is invariant under objectwise quasi-isomorphisms. -/
theorem isOldInduced_iff_of_quasiIso (J : DGFunctor C D) (hJ : J.IsQuasiFullyFaithful)
    {L N : D.LeftModule} (φ : L.Hom N) (hφ : ∀ b, (φ.app b).QuasiIso) :
    IsOldInduced J L ↔ IsOldInduced J N := by
  rw [isOldInduced_iff_bar_orthogonal J hJ L, isOldInduced_iff_bar_orthogonal J hJ N]
  exact forall₂_congr fun M _ => acyclic_iff_of_quasiIso (barMap_quasiIso M φ hφ)

/-- Every objectwise acyclic left dg module is `IsOldInduced`. -/
theorem isOldInduced_of_acyclic (J : DGFunctor C D) (hJ : J.IsQuasiFullyFaithful)
    {L : D.LeftModule} (hL : ∀ b, (L.obj b).Acyclic) : IsOldInduced J L :=
  (isOldInduced_iff_bar_orthogonal J hJ L).mpr fun M _ => barTensor_acyclic M L hL

/-- `IsOldInduced` contains every derived induced module `J.induceLeft X` and every old
representable `D.yoneda (J.obj a)`. -/
theorem isOldInduced_generators (J : DGFunctor C D) (hJ : J.IsQuasiFullyFaithful)
    (X : C.LeftModule) (a : C.Obj) :
    IsOldInduced J (J.induceLeft X) ∧ IsOldInduced J (D.yoneda (J.obj a)) :=
  ⟨J.induced_counit hJ X, J.induced_yoneda hJ a⟩

/-- Two-out-of-three closure of `IsOldInduced` for mapping cones (`WidthLocalizing` +
`LeftBarCone`): if any two of `L`, `N`, `LeftModule.cone u` are `IsOldInduced`, so is the third. -/
theorem isOldInduced_cone_two_of_three (J : DGFunctor C D) (hJ : J.IsQuasiFullyFaithful)
    {L N : D.LeftModule} (u : L.Hom N) :
    (IsOldInduced J L → IsOldInduced J N → IsOldInduced J (LeftModule.cone u)) ∧
    (IsOldInduced J L → IsOldInduced J (LeftModule.cone u) → IsOldInduced J N) ∧
    (IsOldInduced J N → IsOldInduced J (LeftModule.cone u) → IsOldInduced J L) := by
  refine ⟨fun hL hN => J.induced_cone hJ u hL hN, ?_, ?_⟩
  · intro hL hC
    refine (isOldInduced_iff_bar_orthogonal J hJ N).mpr fun M hM => ?_
    have hCA : (barTensor M (LeftModule.cone u)).Acyclic :=
      (isOldInduced_iff_bar_orthogonal J hJ _).mp hC M hM
    have hcone : (GComplex.cone (barMap M u)).Acyclic :=
      (acyclic_iff_of_quasiIso (leftBarCone_quasiIso M u)).mpr hCA
    have hqi : (barMap M u).QuasiIso := (quasiIso_iff_acyclic_cone (barMap M u)).mpr hcone
    exact (acyclic_iff_of_quasiIso hqi).mp
      ((isOldInduced_iff_bar_orthogonal J hJ L).mp hL M hM)
  · intro hN hC
    refine (isOldInduced_iff_bar_orthogonal J hJ L).mpr fun M hM => ?_
    have hCA : (barTensor M (LeftModule.cone u)).Acyclic :=
      (isOldInduced_iff_bar_orthogonal J hJ _).mp hC M hM
    have hcone : (GComplex.cone (barMap M u)).Acyclic :=
      (acyclic_iff_of_quasiIso (leftBarCone_quasiIso M u)).mpr hCA
    have hqi : (barMap M u).QuasiIso := (quasiIso_iff_acyclic_cone (barMap M u)).mpr hcone
    exact (acyclic_iff_of_quasiIso hqi).mpr
      ((isOldInduced_iff_bar_orthogonal J hJ N).mp hN M hM)

/-- Cross-leaf bridge (`WidthLocalizing` + `ConeExchange` + `ConeOctahedron`): `IsOldInduced` is
invariant under `coneSwap`, `coneHomotopy`, and `coneOctahedron`, and closed under exhaustive
filtrations and word-model cones. -/
theorem isOldInduced_cone_algebra_closure (J : DGFunctor C D) (hJ : J.IsQuasiFullyFaithful) :
    (∀ {A B M : D.LeftModule} (ψ : A.Hom M) (ψ' : B.Hom M),
      IsOldInduced J (LeftModule.cone ((LeftModule.coneIncl ψ).comp ψ')) ↔
        IsOldInduced J (LeftModule.cone ((LeftModule.coneIncl ψ').comp ψ))) ∧
    (∀ {N : D.LeftModule} {X : D.Obj} {a b : ℤ}
      (ψ₁ ψ₂ : ((D.yoneda X).bishift a b).Hom N) (w : (N.obj X).V),
      (N.obj X).d w = ψ₂.unitImage - ψ₁.unitImage → w ∈ (N.obj X).deg (a - 1) b →
      (IsOldInduced J (LeftModule.cone ψ₁) ↔ IsOldInduced J (LeftModule.cone ψ₂))) ∧
    (∀ {A N M : D.LeftModule} (ψ : A.Hom N) (φ : N.Hom M),
      IsOldInduced J (LeftModule.cone (LeftModule.conePush ψ φ)) ↔
        IsOldInduced J (LeftModule.cone φ)) ∧
    (∀ {L : D.LeftModule} (F : L.Filtration),
      (∀ n, IsOldInduced J (F.stage n)) → IsOldInduced J L) ∧
    (∀ a : D.Obj,
      IsOldInduced J
        (LeftModule.cone ((J.widthCounit (Bimodule.diagonal D)).cofiberIncl.left a))) :=
  ⟨fun ψ ψ' => isOldInduced_iff_of_quasiIso J hJ
      (LeftModule.coneSwap ψ ψ') (LeftModule.coneSwap_quasiIso ψ ψ'),
   fun ψ₁ ψ₂ w hw hdeg => isOldInduced_iff_of_quasiIso J hJ
      (LeftModule.coneHomotopy ψ₁ ψ₂ w hw hdeg) (LeftModule.coneHomotopy_quasiIso ψ₁ ψ₂ w hw hdeg),
   fun ψ φ => isOldInduced_iff_of_quasiIso J hJ
      (LeftModule.coneOctahedron ψ φ) (LeftModule.coneOctahedron_quasiIso ψ φ),
   fun F hF => J.induced_of_filtration hJ F hF,
   fun a => J.widthWordCone_induced hJ a⟩

/-- Cross-leaf bridge (`WidthLocalizing` + `ChangeOfSewing` + `WidthCounit` + `WidthCapMap`):
a left module `L` is `IsOldInduced J L` if and only if the actual change-of-sewing map
`J.restrictedBarComparison M L` is a quasi-isomorphism for every right cap `M` (equivalently,
at every representable `D.coyoneda b`, or equivalently every `barTensor M (W ⊗ L)` is acyclic). -/
theorem isOldInduced_iff_restrictedBarComparison_quasiIso (J : DGFunctor C D) (L : D.LeftModule) :
    (IsOldInduced J L ↔ ∀ M : D.RightModule, (J.restrictedBarComparison M L).QuasiIso) ∧
    (IsOldInduced J L ↔ ∀ b : D.Obj, (J.restrictedBarComparison (D.coyoneda b) L).QuasiIso) ∧
    (IsOldInduced J L ↔
      ∀ M : D.RightModule,
        (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Acyclic) := by
  have hrep : IsOldInduced J L ↔
      ∀ b : D.Obj, (J.restrictedBarComparison (D.coyoneda b) L).QuasiIso :=
    forall_congr' fun b => (restrictedBarComparison_coyoneda_quasiIso_iff J L b).symm
  have hall : IsOldInduced J L ↔
      ∀ M : D.RightModule, (J.restrictedBarComparison M L).QuasiIso :=
    ⟨fun hL M => (changeOfSewing_restrictedBar_quasiIso_iff J M L).2.2.1.mpr
        (barMap_quasiIso M (J.relativeAug L) hL),
     fun hM => hrep.mpr fun b => hM (D.coyoneda b)⟩
  have hac : IsOldInduced J L ↔
      ∀ M : D.RightModule,
        (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Acyclic :=
    hall.trans (forall_congr' fun M => (changeOfSewing_restrictedBar_quasiIso_iff J M L).1)
  exact ⟨hall, hrep, hac⟩

/-! ### 4.4 Closed even-arrow local nilpotence and propagation across width constructions -/

/-- The cohomology endomorphism induced by a closed even self-arrow `g : (D.Hom x x).V` acting
on `(N.obj x).H`. -/
def leftModuleEvenEnd (N : D.LeftModule) (x : D.Obj) (g : (D.Hom x x).V)
    (closed : (D.Hom x x).d g = 0) (even : (D.Hom x x).sgn g = g) :
    Module.End k (N.obj x).H :=
  GComplex.mapTotalH (N.actL x x g) (N.evenAction_comm x g closed even)

/-- Any left dg-module morphism intertwines the cohomology endomorphisms induced by a closed
even self-arrow `g : (D.Hom x x).V`. -/
theorem leftModule_mapH_evenEnd {N₁ N₂ : D.LeftModule} (φ : N₁.Hom N₂) (x : D.Obj)
    (g : (D.Hom x x).V) (closed : (D.Hom x x).d g = 0) (even : (D.Hom x x).sgn g = g)
    (ξ : (N₁.obj x).H) :
    (φ.app x).mapH (leftModuleEvenEnd N₁ x g closed even ξ) =
      leftModuleEvenEnd N₂ x g closed even ((φ.app x).mapH ξ) := by
  obtain ⟨z, hz, rfl⟩ := (N₁.obj x).exists_cls ξ
  rw [leftModuleEvenEnd, leftModuleEvenEnd, mapTotalH_cls, GComplex.Hom.mapH_cls,
    GComplex.Hom.mapH_cls, mapTotalH_cls]
  exact (N₂.obj x).cls_congr _ _ (φ.natural x x g z)

/-- Local nilpotence of a closed even endomorphism `g : (D.Hom x x).V` transfers across any
left dg-module morphism that is a quasi-isomorphism at `x`. -/
theorem leftModule_even_torsion_iff_of_quasiIso {N₁ N₂ : D.LeftModule} (φ : N₁.Hom N₂) (x : D.Obj)
    (hφ : (φ.app x).QuasiIso) (g : (D.Hom x x).V)
    (closed : (D.Hom x x).d g = 0) (even : (D.Hom x x).sgn g = g) :
    LocallyNilpotentEnd (leftModuleEvenEnd N₁ x g closed even) ↔
      LocallyNilpotentEnd (leftModuleEvenEnd N₂ x g closed even) :=
  locallyNilpotentEnd_iff_of_conj (LinearEquiv.ofBijective (φ.app x).mapH hφ)
    (leftModuleEvenEnd N₁ x g closed even) (leftModuleEvenEnd N₂ x g closed even)
    (leftModule_mapH_evenEnd φ x g closed even)

/-- Reformulation of `WidthProductBar.barTotalH_torsion_of_layers` using `LocallyNilpotentEnd`. -/
theorem barTotalH_locallyNilpotent_of_layers (M : C.RightModule) (L : C.LeftModule)
    (f : Module.End k (barTensor M L).V) (hf : PreservesLengthLinear M L f)
    (hc : ∀ x, f ((barTensor M L).d x) = (barTensor M L).d (f x))
    (kill : ∀ n, LocallyNilpotentEnd (barPageOneMap M L f hf hc n)) :
    LocallyNilpotentEnd (GComplex.mapTotalH f hc) :=
  barTotalH_torsion_of_layers M L f hf hc kill

/-- Reformulation of `WidthProductBar.barMapFirst_torsion` using `LocallyNilpotentEnd`. -/
theorem barMapFirst_locallyNilpotent (M : C.RightModule) (L : C.LeftModule)
    (f : ∀ a, Module.End k (M.obj a).V)
    (fc : ∀ a x, f a ((M.obj a).d x) = (M.obj a).d (f a x))
    (bc : ∀ x, barMapFirst f L ((barTensor M L).d x) = (barTensor M L).d (barMapFirst f L x))
    (kill : ∀ a, LocallyNilpotentEnd (GComplex.mapTotalH (f a) (fc a))) :
    LocallyNilpotentEnd (GComplex.mapTotalH (barMapFirst f L) bc) :=
  barMapFirst_torsion M L f fc bc kill

/-- Cross-leaf bridge (`WidthProductBar` + `DerivedChangeOfRings`): if a closed even self-arrow
`g : (D.Hom x x).V` acts locally nilpotently on `(D.Hom (J.obj c) x).H` for every old object `c`,
then `g` acts locally nilpotently on `((J.induceLeft X).obj x).H` for every `X : C.LeftModule`. -/
theorem induceLeft_even_torsion (J : DGFunctor C D) (X : C.LeftModule) (x : D.Obj)
    (g : (D.Hom x x).V) (closed : (D.Hom x x).d g = 0) (even : (D.Hom x x).sgn g = g)
    (kill : ∀ c : C.Obj,
      LocallyNilpotentEnd (leftModuleEvenEnd (D.yoneda (J.obj c)) x g closed even)) :
    LocallyNilpotentEnd (leftModuleEvenEnd (J.induceLeft X) x g closed even) :=
  tensorLeft_even_torsion X (Bimodule.ofFunctor J) x g closed even kill

/-- Cross-leaf bridge (`WidthProductBar` + `WidthLocalizing` + `DerivedChangeOfRings`): if `L`
is `IsOldInduced J L` and a closed even self-arrow `g : (D.Hom x x).V` is locally nilpotent on
every old-object Hom `(D.Hom (J.obj c) x).H`, then `g` is locally nilpotent on `(L.obj x).H`. -/
theorem isOldInduced_even_torsion (J : DGFunctor C D) {L : D.LeftModule}
    (hL : IsOldInduced J L) (x : D.Obj) (g : (D.Hom x x).V)
    (closed : (D.Hom x x).d g = 0) (even : (D.Hom x x).sgn g = g)
    (kill : ∀ c : C.Obj,
      LocallyNilpotentEnd (leftModuleEvenEnd (D.yoneda (J.obj c)) x g closed even)) :
    LocallyNilpotentEnd (leftModuleEvenEnd L x g closed even) :=
  (leftModule_even_torsion_iff_of_quasiIso (J.relativeAug L) x (hL x) g closed even).mp
    (induceLeft_even_torsion J (J.restrictLeft L) x g closed even kill)

/-- Cross-leaf bridge (`WidthProductBar` + `WidthCounit`): if a closed even self-arrow
`g : (D.Hom x x).V` acts locally nilpotently on `(D.Hom (J.obj c) x).H` for every `c : C.Obj`,
then `g` acts locally nilpotently on the source of `J.widthCounit P` at `(t, x)` for every
bimodule `P : Bimodule E D`. -/
theorem widthCounit_source_even_torsion (J : DGFunctor C D) (P : Bimodule E D) (t : E.Obj)
    (x : D.Obj) (g : (D.Hom x x).V) (closed : (D.Hom x x).d g = 0) (even : (D.Hom x x).sgn g = g)
    (kill : ∀ c : C.Obj,
      LocallyNilpotentEnd (leftModuleEvenEnd (D.yoneda (J.obj c)) x g closed even)) :
    LocallyNilpotentEnd
      (leftModuleEvenEnd (((P.restrictTarget J).tensor (Bimodule.ofFunctor J)).left t)
        x g closed even) :=
  tensorLeft_even_torsion ((P.restrictTarget J).left t) (Bimodule.ofFunctor J) x g closed even kill

/-- Cross-leaf bridge (`WidthProductBar` + `WidthCapMap`): local nilpotence of a closed even
self-arrow `g : (D.Hom x x).V` on `((J.widthCofiber (diagonal D)).tensorLeft L).obj x` is
equivalent to its local nilpotence on `(J.relativeRemainder L 1).obj x`. -/
theorem widthCap_even_torsion_iff_remainder (J : DGFunctor C D) (L : D.LeftModule) (x : D.Obj)
    (g : (D.Hom x x).V) (closed : (D.Hom x x).d g = 0) (even : (D.Hom x x).sgn g = g) :
    LocallyNilpotentEnd
      (leftModuleEvenEnd ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L) x g closed even) ↔
    LocallyNilpotentEnd (leftModuleEvenEnd (J.relativeRemainder L 1) x g closed even) :=
  leftModule_even_torsion_iff_of_quasiIso (J.widthCapModule L) x
    (widthCapModule_app_quasiIso J L x) g closed even

/-- Cross-leaf bridge (`WidthProductBar` + `ConeExchange` + `ConeOctahedron`): closed even-arrow
local nilpotence is invariant under `coneSwap`, `coneHomotopy`, and `coneOctahedron`. -/
theorem cone_even_torsion_invariance (x : D.Obj) (g : (D.Hom x x).V)
    (closed : (D.Hom x x).d g = 0) (even : (D.Hom x x).sgn g = g) :
    (∀ {A B M : D.LeftModule} (ψ : A.Hom M) (ψ' : B.Hom M),
      LocallyNilpotentEnd
        (leftModuleEvenEnd (LeftModule.cone ((LeftModule.coneIncl ψ).comp ψ')) x g closed even) ↔
      LocallyNilpotentEnd
        (leftModuleEvenEnd (LeftModule.cone ((LeftModule.coneIncl ψ').comp ψ)) x g closed even)) ∧
    (∀ {A N M : D.LeftModule} (ψ : A.Hom N) (φ : N.Hom M),
      LocallyNilpotentEnd
        (leftModuleEvenEnd (LeftModule.cone (LeftModule.conePush ψ φ)) x g closed even) ↔
      LocallyNilpotentEnd (leftModuleEvenEnd (LeftModule.cone φ) x g closed even)) :=
  ⟨fun ψ ψ' => leftModule_even_torsion_iff_of_quasiIso (LeftModule.coneSwap ψ ψ') x
      (LeftModule.coneSwap_quasiIso ψ ψ' x) g closed even,
   fun ψ φ => leftModule_even_torsion_iff_of_quasiIso (LeftModule.coneOctahedron ψ φ) x
      (LeftModule.coneOctahedron_quasiIso ψ φ x) g closed even⟩

/-- Bundled Section 4 package uniting `WidthKanSewing`, `WidthQuotientDiagonal`,
`WidthLocalizing`, `WidthProductBar`, and `ChangeOfSewing` for a dg quotient pair `(J, π)`. -/
structure WidthKanSewingQuotientPackage (J : DGFunctor C D) (π : DGFunctor D Q) : Type where
  /-- Quasi-full faithfulness of the smaller-width inclusion `J`. -/
  qff : J.IsQuasiFullyFaithful
  /-- Acyclicity of quotient Homs into killed old-object images. -/
  kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic
  /-- Drinfeld's induced-cofiber criterion for `π.leftCofiber a`. -/
  induced : ∀ a, IsOldInduced J (π.leftCofiber a)
  /-- Bigraded Hom equivalence comparing the width diagonal cofiber to quotient Homs. -/
  homDegree : ∀ (a b : D.Obj) (h q : ℤ),
    ((J.widthCofiber (Bimodule.diagonal D)).obj a b).Hdeg h q ≃ₗ[k]
      (Q.Hom (π.obj a) (π.obj b)).Hdeg h q

/-- Canonical constructor for `WidthKanSewingQuotientPackage` from Drinfeld's hypotheses. -/
def mkWidthKanSewingQuotientPackage (J : DGFunctor C D) (π : DGFunctor D Q)
    (hJ : J.IsQuasiFullyFaithful)
    (kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic)
    (induced : ∀ a d, (J.relativeAugApp (π.leftCofiber a) d).QuasiIso) :
    WidthKanSewingQuotientPackage J π where
  qff := hJ
  kills := kills
  induced := induced
  homDegree := J.widthQuotientHomDegree π hJ kills induced

/-- Constructor for `WidthKanSewingQuotientPackage` from an unnormalized word-model comparison
`u : W → π.quotientDiagonal` and contracting homotopies for old-object identities (automatically
supplying both `kills` and `induced` via `WidthQuotientDiagonal` and `WidthLocalizing`). -/
def mkWidthKanSewingQuotientPackageOfWordModel (J : DGFunctor C D) (π : DGFunctor D Q)
    (hJ : J.IsQuasiFullyFaithful)
    (hcontract : ∀ c : C.Obj,
      ∃ v, (Q.Hom (π.obj (J.obj c)) (π.obj (J.obj c))).d v = Q.id (π.obj (J.obj c)))
    (u : Bimodule.Hom (J.widthCofiber (Bimodule.diagonal D)) π.quotientDiagonal)
    (hu : ∀ a b, (u.app a b).QuasiIso)
    (hunit : ∀ a b z,
      (u.app a b).f (((J.widthCounit (Bimodule.diagonal D)).cofiberIncl.app a b).f z) =
        (π.map a b).f z) :
    WidthKanSewingQuotientPackage J π :=
  mkWidthKanSewingQuotientPackage J π hJ
    (kills_of_id_boundaries J π hcontract)
    (fun a b => J.induced_of_widthWordModel hJ π u hu hunit a b)

namespace WidthKanSewingQuotientPackage

variable {J : DGFunctor C D} {π : DGFunctor D Q}

/-- Bigraded quotient Hom comparison from `WidthKanSewingQuotientPackage`. -/
def homDegreeEquiv (P : WidthKanSewingQuotientPackage J π) (a b : D.Obj) (h q : ℤ) :
    ((J.widthCofiber (Bimodule.diagonal D)).obj a b).Hdeg h q ≃ₗ[k]
      (Q.Hom (π.obj a) (π.obj b)).Hdeg h q :=
  J.widthQuotientHomDegree π P.qff P.kills P.induced a b h q

/-- Bigraded Kan-sewing equivalence from the paired width cofiber to `barTensor (π.induceRight M)
(π.induceLeft L)`. -/
def pairingKanHdegEquiv (P : WidthKanSewingQuotientPackage J π)
    (M : D.RightModule) (L : D.LeftModule) (h q : ℤ) :
    (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Hdeg h q ≃ₗ[k]
      (barTensor (π.induceRight M) (π.induceLeft L)).Hdeg h q :=
  widthPairingQuotientKanHdegEquiv J π P.qff P.kills P.induced M L h q

/-- Bigraded completed-quotient equivalence for any quasi-fully faithful completion `ι : Q → T`. -/
def completedKanHdegEquiv (P : WidthKanSewingQuotientPackage J π)
    (ι : DGFunctor Q T) (hι : ι.IsQuasiFullyFaithful)
    (M : D.RightModule) (L : D.LeftModule) (h q : ℤ) :
    (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Hdeg h q ≃ₗ[k]
      (barTensor ((π.comp ι).induceRight M) ((π.comp ι).induceLeft L)).Hdeg h q :=
  widthPairingCompletedQuotientHdegEquiv J π ι hι P.qff P.kills P.induced M L h q

/-- Total-cohomology equivalence from the actual change-of-sewing cofiber to Kan sewing over `Q`. -/
def changeOfSewingKanEquiv (P : WidthKanSewingQuotientPackage J π)
    (M : D.RightModule) (L : D.LeftModule) :
    (GComplex.cone (J.restrictedBarComparison M L)).H ≃ₗ[k]
      (barTensor (π.induceRight M) (π.induceLeft L)).H :=
  let hz := π.quotientSewing_zigzag M L
  (J.changeOfSewingCofiber M L).trans
    ((J.widthQuotientDiagonalPairing π P.qff P.kills P.induced M L).trans
      ((LinearEquiv.ofBijective _ hz.1).trans (LinearEquiv.ofBijective _ hz.2).symm))

/-- Closed even-arrow local nilpotence propagates from old-object Homs to every quotient cofiber
`π.leftCofiber a`. -/
theorem leftCofiber_even_torsion (P : WidthKanSewingQuotientPackage J π)
    (a x : D.Obj) (g : (D.Hom x x).V)
    (closed : (D.Hom x x).d g = 0) (even : (D.Hom x x).sgn g = g)
    (kill : ∀ c : C.Obj,
      LocallyNilpotentEnd (leftModuleEvenEnd (D.yoneda (J.obj c)) x g closed even)) :
    LocallyNilpotentEnd (leftModuleEvenEnd (π.leftCofiber a) x g closed even) :=
  isOldInduced_even_torsion J (P.induced a) x g closed even kill

end WidthKanSewingQuotientPackage

end WidthKanSewingLocalizingProductBar

/-! ## Section 5: Master width Kan-sewing and cone-octahedron unifying assembly -/

section MasterAssembly

variable {k : Type} [Field k] {C D E Q T : DGCat k}

/-- Top-level master package uniting all fifteen `ExoticS4.Lib.Homological.DGCat` leaves:
derived change-of-rings & cap-tensor (`Section 1`), width counit/diagonal/cap-map/pairing duality
(`Section 3`), and Kan-sewing / quotient-diagonal / localizing / product-bar / change-of-sewing
(`Section 4`). -/
structure WidthKanSewingConeMasterPackage
    (J : DGFunctor C D) (π : DGFunctor D Q) (M : D.RightModule) (L : D.LeftModule) where
  /-- Section 1 package: derived change of rings and derived cap-tensor for `(J, M, L|_C)`. -/
  capPkg : DerivedChangeOfRingsCapPackage J M (J.restrictLeft L)
  /-- Section 3 package: width counit, diagonal, cap map, and pairing duality for `(J, M, L)`. -/
  dualityPkg : WidthCounitPairingDualityPackage J M L
  /-- Section 4 package: Kan sewing, quotient diagonal, localizing, and product bar for `(J, π)`. -/
  quotientPkg : WidthKanSewingQuotientPackage J π

/-- Canonical constructor for `WidthKanSewingConeMasterPackage`. -/
def mkWidthKanSewingConeMasterPackage (J : DGFunctor C D) (π : DGFunctor D Q)
    (hJ : J.IsQuasiFullyFaithful)
    (kills : ∀ a c, (Q.Hom (π.obj a) (π.obj (J.obj c))).Acyclic)
    (induced : ∀ a d, (J.relativeAugApp (π.leftCofiber a) d).QuasiIso)
    (M : D.RightModule) (L : D.LeftModule) :
    WidthKanSewingConeMasterPackage J π M L where
  capPkg := mkDerivedChangeOfRingsCapPackage J M (J.restrictLeft L)
  dualityPkg := mkWidthCounitPairingDualityPackage J M L
  quotientPkg := mkWidthKanSewingQuotientPackage J π hJ kills induced

/-- Constructor for `WidthKanSewingConeMasterPackage` from an unnormalized word-model comparison
and old-object identity contractions. -/
def mkWidthKanSewingConeMasterPackageOfWordModel (J : DGFunctor C D) (π : DGFunctor D Q)
    (hJ : J.IsQuasiFullyFaithful)
    (hcontract : ∀ c : C.Obj,
      ∃ v, (Q.Hom (π.obj (J.obj c)) (π.obj (J.obj c))).d v = Q.id (π.obj (J.obj c)))
    (u : Bimodule.Hom (J.widthCofiber (Bimodule.diagonal D)) π.quotientDiagonal)
    (hu : ∀ a b, (u.app a b).QuasiIso)
    (hunit : ∀ a b z,
      (u.app a b).f (((J.widthCounit (Bimodule.diagonal D)).cofiberIncl.app a b).f z) =
        (π.map a b).f z)
    (M : D.RightModule) (L : D.LeftModule) :
    WidthKanSewingConeMasterPackage J π M L where
  capPkg := mkDerivedChangeOfRingsCapPackage J M (J.restrictLeft L)
  dualityPkg := mkWidthCounitPairingDualityPackage J M L
  quotientPkg :=
    mkWidthKanSewingQuotientPackageOfWordModel J π hJ hcontract u hu hunit

/-- **Master Theorem 1 (Seven-Way Width Sewing, Pairing & Quotient Equivalences).**
Unites `ChangeOfRings`, `DerivedChangeOfRings`, `DerivedCapTensor`, `WidthCounit`,
`WidthDiagonal`, `WidthCapMap`, `WidthPairing`, `WidthKanSewing`, `WidthQuotientDiagonal`, and
`ChangeOfSewing`: simultaneously delivers the canonical equivalences connecting the actual
change-of-sewing cofiber, the paired width diagonal cofiber, the paired diagonal counit cone, the
tested relative remainder, the tested induction counit cone, the paired restricted quotient
diagonal, the Kan-extended quotient bar over `Q`, and any quasi-fully faithful completion
`ι : Q → T`, together with the bigraded derived change-of-rings and cap-tensor identifications. -/
theorem master_seven_way_width_sewing_equivalences
    {J : DGFunctor C D} {π : DGFunctor D Q} {M : D.RightModule} {L : D.LeftModule}
    (P : WidthKanSewingConeMasterPackage J π M L)
    (ι : DGFunctor Q T) (hι : ι.IsQuasiFullyFaithful) (h q : ℤ) :
    Nonempty ((GComplex.cone (J.restrictedBarComparison M L)).H ≃ₗ[k]
      (barTensor (π.induceRight M) (π.induceLeft L)).H) ∧
    Nonempty ((GComplex.cone (J.restrictedBarComparison M L)).H ≃ₗ[k]
      (barTensor ((π.comp ι).induceRight M) ((π.comp ι).induceLeft L)).H) ∧
    Nonempty ((GComplex.cone (barMap M
        ((J.widthCounit (Bimodule.diagonal D)).tensorLeft L))).Hdeg h q ≃ₗ[k]
      (barTensor (π.induceRight M) (π.induceLeft L)).Hdeg h q) ∧
    Nonempty ((barTensor M (J.relativeRemainder L 1)).Hdeg h q ≃ₗ[k]
      (barTensor ((π.comp ι).induceRight M) ((π.comp ι).induceLeft L)).Hdeg h q) ∧
    Nonempty ((GComplex.cone (barMap M (J.relativeAug L))).Hdeg h q ≃ₗ[k]
      (barTensor M (π.quotientDiagonal.tensorLeft L)).Hdeg h q) ∧
    Nonempty ((barTensor M (J.induceLeft (J.restrictLeft L))).Hdeg h q ≃ₗ[k]
      (barTensor (J.restrictRight M) (J.restrictLeft L)).Hdeg h q) ∧
    (∀ c : C.Obj, Nonempty
      (((((Bimodule.ofFunctor J).leftCapResolution).tensor M.asBimodule).obj c ()).Hdeg h q ≃ₗ[k]
        ((J.restrictRight M).obj c).Hdeg h q)) := by
  refine ⟨⟨P.quotientPkg.changeOfSewingKanEquiv M L⟩,
    ⟨changeOfSewingCompletedQuotientEquiv J π ι hι
      P.quotientPkg.qff P.quotientPkg.kills P.quotientPkg.induced M L⟩,
    ⟨(widthPairedConeHdegEquiv J M L h q).symm.trans
      (P.quotientPkg.pairingKanHdegEquiv M L h q)⟩,
    ⟨(widthCapModuleTestHdegEquiv J M L h q).symm.trans
      (P.quotientPkg.completedKanHdegEquiv ι hι M L h q)⟩,
    ⟨(widthPairedConeAugConeHdegEquiv J M L h q).symm.trans
      ((widthPairedConeHdegEquiv J M L h q).symm.trans
        (widthQuotientDiagonalPairingHdegEquiv J π
          P.quotientPkg.qff P.quotientPkg.kills P.quotientPkg.induced M L h q))⟩,
    ⟨P.capPkg.hdegEquiv h q⟩,
    fun c => ⟨ofFunctorLeftCapResolutionTensorHdegEquiv J M c h q⟩⟩

/-- **Master Theorem 2 (Six-Way Drinfeld Localizing & Sewing Criterion with Triangulated Closure).**
Unites `WidthLocalizing`, `ChangeOfSewing`, `WidthCounit`, `WidthDiagonal`, `WidthCapMap`,
`WidthPairing`, `WidthKanSewing`, `WidthQuotientDiagonal`, `ConeExchange`, and `ConeOctahedron`:
characterizes `IsOldInduced J L` simultaneously by bar-orthogonality, universal change-of-sewing
quasi-isomorphism, representable change-of-sewing quasi-isomorphism, vanishing of the paired width
cofiber, and vanishing of Kan-extended quotient sewing over `Q`, together with triangulated
closure under cones (2-out-of-3), `coneSwap`, `coneHomotopy`, `coneOctahedron`, and exhaustive
filtrations. -/
theorem master_drinfeld_localizing_and_sewing_criterion
    {J : DGFunctor C D} {π : DGFunctor D Q}
    (P : WidthKanSewingQuotientPackage J π) (L : D.LeftModule) :
    (IsOldInduced J L ↔
      ∀ M : D.RightModule, (∀ c, (M.obj (J.obj c)).Acyclic) → (barTensor M L).Acyclic) ∧
    (IsOldInduced J L ↔
      ∀ M : D.RightModule, (J.restrictedBarComparison M L).QuasiIso) ∧
    (IsOldInduced J L ↔
      ∀ b : D.Obj, (J.restrictedBarComparison (D.coyoneda b) L).QuasiIso) ∧
    (IsOldInduced J L ↔
      ∀ M : D.RightModule,
        (barTensor M ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft L)).Acyclic) ∧
    (IsOldInduced J L ↔
      ∀ M : D.RightModule, (barTensor (π.induceRight M) (π.induceLeft L)).Acyclic) ∧
    (∀ {L₁ L₂ : D.LeftModule} (u : L₁.Hom L₂),
      (IsOldInduced J L₁ → IsOldInduced J L₂ → IsOldInduced J (LeftModule.cone u)) ∧
      (IsOldInduced J L₁ → IsOldInduced J (LeftModule.cone u) → IsOldInduced J L₂) ∧
      (IsOldInduced J L₂ → IsOldInduced J (LeftModule.cone u) → IsOldInduced J L₁)) ∧
    (∀ {A N K : D.LeftModule} (ψ : A.Hom N) (φ : N.Hom K),
      IsOldInduced J (LeftModule.cone (LeftModule.conePush ψ φ)) ↔
        IsOldInduced J (LeftModule.cone φ)) := by
  have hsew := isOldInduced_iff_restrictedBarComparison_quasiIso J L
  have hquot : IsOldInduced J L ↔
      ∀ M : D.RightModule, (barTensor (π.induceRight M) (π.induceLeft L)).Acyclic :=
    hsew.1.trans (forall_congr' fun M =>
      restrictedBarComparison_quasiIso_iff_quotient_acyclic J π P.qff P.kills P.induced M L)
  exact ⟨isOldInduced_iff_bar_orthogonal J P.qff L, hsew.1, hsew.2.1, hsew.2.2, hquot,
    fun u => isOldInduced_cone_two_of_three J P.qff u,
    (isOldInduced_cone_algebra_closure J P.qff).2.2.1⟩

/-- **Master Theorem 3 (Common Diagonal Strictness, Octahedral Refinement & Derived Base-Change).**
Unites `CommonDiagonal`, `ConeExchange`, `ConeOctahedron`, `ChangeOfRings`,
`DerivedChangeOfRings`, and `DerivedCapTensor`: for any `ConeOctahedronCommonDiagonalPackage F G`,
simultaneously transfers strictness, quasi-fully-faithfulness, arbitrary relative bounds on left
and right cofibers, bigraded left/right cofibers, derived induction and restriction bars, and
octahedral postcomposition criteria. -/
theorem master_common_diagonal_strictness_and_base_change
    {F G : DGFunctor C D} (P : ConeOctahedronCommonDiagonalPackage F G)
    (Q' : DGFunctor D E) (M : D.RightModule) (X : C.LeftModule)
    (a b : C.Obj) (n h q : ℤ) :
    (F.IsStrict ↔ G.IsStrict) ∧
    (F.IsQuasiFullyFaithful ↔ G.IsQuasiFullyFaithful) ∧
    ((F.leftCofiber a).HasRelativeBound n ↔ (G.leftCofiber a).HasRelativeBound n) ∧
    ((F.rightCofiber a).HasRelativeBound n ↔ (G.rightCofiber a).HasRelativeBound n) ∧
    Nonempty (((F.leftCofiber a).obj b).Hdeg h q ≃ₗ[k] ((G.leftCofiber a).obj b).Hdeg h q) ∧
    Nonempty ((barTensor M (F.induceLeft X)).Hdeg h q ≃ₗ[k]
      (barTensor M (G.induceLeft X)).Hdeg h q) ∧
    Nonempty ((barTensor (F.restrictRight M) X).Hdeg h q ≃ₗ[k]
      (barTensor (G.restrictRight M) X).Hdeg h q) ∧
    (((barTensor M (F.induceLeft X)).CohGE n ↔ (barTensor M (G.induceLeft X)).CohGE n) ∧
      ((barTensor (F.restrictRight M) X).CohGE n ↔ (barTensor (G.restrictRight M) X).CohGE n)) ∧
    (((LeftModule.conePush (F.yonedaMap a)
        ((F.postcomposeDiagonal Q').left a)).app b).QuasiIso ↔
      (Q'.map (F.obj a) (F.obj b)).QuasiIso) := by
  have htr := P.transfer_induction_and_restriction M X n
  exact ⟨P.strict_iff, P.qff_iff, P.leftBound_iff a n, P.rightBound_iff a n,
    ⟨commonDiagonalLeftCofiberHdegEquiv P.sewing.toCommonDiagonal a b h q⟩,
    ⟨commonSewingTestedInductionHdegEquiv P.sewing M X h q⟩,
    ⟨commonSewingRestrictedBarHdegEquiv P.sewing M X h q⟩,
    ⟨htr.2.2.1, htr.2.2.2⟩,
    postcomposeLeftCofiberPush_quasiIso_iff F Q' a b⟩

/-- **Master Theorem 4 (Negative-Degree Quotient Hom Obstruction & Closed Even-Arrow Torsion
Propagation).**
Unites `WidthQuotientDiagonal`, `WidthCounit`, `WidthLocalizing`, `WidthProductBar`,
`DerivedChangeOfRings`, `WidthCapMap`, and `ConeOctahedron`:
1. Any closed degree-zero smaller-stage bar word with nonzero homology and vanishing `widthCounit`
   detects a nonzero class in `(Q.Hom (π.obj a) (π.obj b)).Hdeg (-1) q`.
2. Any closed even self-arrow `g : (D.Hom x x).V` that is locally nilpotent on every old-object
   Hom `(D.Hom (J.obj c) x).H` propagates simultaneously to `J.induceLeft X`, every `IsOldInduced`
   left module `L`, every quotient cofiber `π.leftCofiber a`, and every width-counit bar source
   `((R.restrictTarget J).tensor (Bimodule.ofFunctor J)).left t`. -/
theorem master_negative_obstruction_and_even_torsion
    {J : DGFunctor C D} {π : DGFunctor D Q}
    (P : WidthKanSewingQuotientPackage J π)
    (x : D.Obj) (g : (D.Hom x x).V)
    (closed : (D.Hom x x).d g = 0) (even : (D.Hom x x).sgn g = g)
    (kill : ∀ c : C.Obj,
      LocallyNilpotentEnd (leftModuleEvenEnd (D.yoneda (J.obj c)) x g closed even)) :
    (∀ (a b : D.Obj) (q : ℤ)
      (w : ((((Bimodule.diagonal D).restrictTarget J).tensor (Bimodule.ofFunctor J)).obj a b).V)
      (hw : ((((Bimodule.diagonal D).restrictTarget J).tensor
        (Bimodule.ofFunctor J)).obj a b).d w = 0)
      (_deg : w ∈ ((((Bimodule.diagonal D).restrictTarget J).tensor
        (Bimodule.ofFunctor J)).obj a b).deg 0 q)
      (_nonzero : ((((Bimodule.diagonal D).restrictTarget J).tensor
        (Bimodule.ofFunctor J)).obj a b).cls w hw ≠ 0)
      (_zero : ((J.widthCounit (Bimodule.diagonal D)).app a b).f w = 0),
      ∃ η : (Q.Hom (π.obj a) (π.obj b)).Hdeg (-1) q,
        (η : (Q.Hom (π.obj a) (π.obj b)).H) ≠ 0) ∧
    (∀ X : C.LeftModule,
      LocallyNilpotentEnd (leftModuleEvenEnd (J.induceLeft X) x g closed even)) ∧
    (∀ (L : D.LeftModule), IsOldInduced J L →
      LocallyNilpotentEnd (leftModuleEvenEnd L x g closed even)) ∧
    (∀ a : D.Obj,
      LocallyNilpotentEnd (leftModuleEvenEnd (π.leftCofiber a) x g closed even)) ∧
    (∀ (R : Bimodule E D) (t : E.Obj),
      LocallyNilpotentEnd
        (leftModuleEvenEnd (((R.restrictTarget J).tensor (Bimodule.ofFunctor J)).left t)
          x g closed even)) :=
  ⟨fun a b q w hw deg nonzero zero =>
      widthQuotientHom_negative_class J π P.qff P.kills P.induced a b q w hw deg nonzero zero,
   fun X => induceLeft_even_torsion J X x g closed even kill,
   fun _ hL => isOldInduced_even_torsion J hL x g closed even kill,
   fun a => P.leftCofiber_even_torsion a x g closed even kill,
   fun R t => widthCounit_source_even_torsion J R t x g closed even kill⟩

end MasterAssembly

end ExoticS4.DGCat.WidthKanSewingConeAssembly
