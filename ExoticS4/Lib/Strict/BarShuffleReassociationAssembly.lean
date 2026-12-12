/-
Assembly of horizontal dg-bimodule bar composition, linear and differential bar reassociation,
Mac Lane pentagon coherence, Koszul-signed Eilenberg–Zilber bar-tail shuffles, and two-sided
bar tensor shuffles (Paper F §2, l.205–266, 299–311, 427–438, 562–576, 606–690;
Paper X l.243–262; Route S K.0 & K.9).
-/
module

public import ExoticS4.Lib.Strict.BarCompose
public import ExoticS4.Lib.Strict.BarComposeMap
public import ExoticS4.Lib.Strict.BarReassociateLinear
public import ExoticS4.Lib.Strict.BarReassociate
public import ExoticS4.Lib.Strict.BarCoherence
public import ExoticS4.Lib.Strict.BarShuffleCore
public import ExoticS4.Lib.Strict.BarShuffle
public import ExoticS4.Lib.Strict.BarShuffleAssoc
public import ExoticS4.Lib.Strict.BarShuffleUnit
public import ExoticS4.Lib.Strict.BarTensorShuffle
public import ExoticS4.Lib.Strict.BarShuffleNaturality
public import ExoticS4.Lib.Strict.BarShuffleSymmetry
public import ExoticS4.Lib.Strict.BarTensorShuffleAssoc
public import ExoticS4.Lib.Strict.BarTensorShuffleSymmetry
public import ExoticS4.Lib.Strict.BarTensorShuffleUnit

/-!
# Bar composition, reassociation, and Eilenberg–Zilber shuffle assembly

This pure-library assembly unifies fifteen strict bar-construction leaves of `ExoticS4/Lib/Strict/`
into five interoperable sections and a top-level master symmetric monoidal interchange bridge:

1. **`BarCompositionFunctorialityPackage`** (`BarCompose`, `BarComposeMap`): packages horizontal
   dg-bimodule composition `Bimodule.tensor` and strict bifunctorial maps `Hom.tensor`, proves
   right-variable quasi-isomorphism invariance (`barMapRight_quasiIso`) via `RightModule.cone` and
   `barMapFirst_d`, establishes full bifunctorial quasi-isomorphism preservation over a field
   (`hom_tensor_quasiIso`), constructs cohomological residual actions and diagonal left-unit
   naturality, and lifts strict bimodule isomorphisms across horizontal composition.
2. **`BarReassociationCoherencePackage`** (`BarReassociateLinear`, `BarReassociate`,
   `BarCoherence`): identifies the explicit recursive unnesting map `unnestV` with the linear
   Fubini equivalence `barAssocLinear` and chain associator `barAssoc`, upgrades `associatorHom`
   to a strict bimodule isomorphism `associatorIso` with explicit `barPair` and `tensorWord`
   formulas, proves four-fold naturality and Mac Lane's five-fold associahedron coherence, and
   descends pentagon coherence to `H` and `Hdeg h q` linear equivalences.
3. **`BarTailShuffleMonoidalPackage`** (`BarShuffleCore`, `BarShuffle`, `BarShuffleAssoc`,
   `BarShuffleUnit`, `BarShuffleNaturality`, `BarShuffleSymmetry`): upgrades `pushTail`,
   `pushTailAssoc`, and `braidTail` to total chain maps on `barTailTotal`, establishes strict
   `GComplex.Hom` naturality, associativity, Koszul braiding (with involution), and left/right
   unitality for `ezTotalHom`, constructs inverse associators, and induces the symmetric monoidal
   bar-tail shuffle laws on cohomology.
4. **`BarTensorShuffleMonoidalPackage`** (`BarTensorShuffle`, `BarTensorShuffleAssoc`,
   `BarTensorShuffleSymmetry`, `BarTensorShuffleUnit`): lifts all four two-sided Eilenberg–Zilber
   shuffle coherence laws to strict `GComplex.Hom` identities, constructs the strict bimodule
   interchange morphism
   `bimoduleTensorShuffleHom : (P₁ ⊗ Q₁) ⊠ (P₂ ⊗ Q₂) → (P₁ ⊠ P₂) ⊗ (Q₁ ⊠ Q₂)`
   with both exterior naturality laws in every degree, and proves its strict naturality,
   associativity, and Koszul braiding.
5. **Master Bar Shuffle & Reassociation Coherence Assembly (`BarShuffleReassociationMaster`)**:
   proves the strict bimodule interchange–associator hexagon commuting `bimoduleTensorShuffleHom`
   with `associatorInvHom` and `associatorHom` on the nose over any commutative ring, and bundles
   all five packages into a unified symmetric monoidal bar-composition, reassociation, and
   Eilenberg–Zilber shuffle interface.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 16

namespace ExoticS4.Strict.BarShuffleReassociationAssembly

open TensorProduct DirectSum DGCat GComplex Bimodule DGCat.BarEndpoint

/-! ## 0. Shared Homological & Strict Bimodule Isomorphism Infrastructure -/

section HomologicalInfrastructure

variable {k : Type} [CommRing k]

/-- The homogeneous cohomology projection fixes every class already lying in `A.Hdeg h q`. -/
theorem hProj_of_mem_Hdeg (A : GComplex k) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.HProj (h, q) ξ = ξ := by
  obtain ⟨x, hx, hxdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [A.HProj_cls (h, q) x hx]
  exact A.cls_congr _ hx (A.proj_of_mem (h, q) hxdeg)

/-- Composition of two quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_comp {A B C : GComplex k} {f : GComplex.Hom A B} {g : GComplex.Hom B C}
    (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso := by
  change Function.Bijective (g.comp f).mapH
  have hcomp : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp g f ξ
  rw [hcomp]
  exact hg.comp hf

/-- Associativity of composition of `GComplex.Hom` chain maps. -/
theorem hom_comp_assoc {A B C D : GComplex k}
    (h : GComplex.Hom C D) (g : GComplex.Hom B C) (f : GComplex.Hom A B) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  GComplex.Hom.ext (LinearMap.ext fun _ => rfl)

/-- A quasi-isomorphism directly witnesses `GComplex.QuasiIsomorphic`. -/
theorem quasiIsomorphic_of_quasiIso {A B : GComplex k} {φ : GComplex.Hom A B}
    (hφ : φ.QuasiIso) : GComplex.QuasiIsomorphic A B :=
  ⟨A, GComplex.Hom.id A, φ,
    (GComplex.Hom.id A).quasiIso_of_bijective Function.bijective_id, hφ⟩

/-- Total cohomology `k`-linear equivalence induced by a quasi-isomorphism. -/
def hEquivOfQuasiIso {A B : GComplex k} (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) :
    A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofBijective φ.mapH hφ

@[simp] theorem hEquivOfQuasiIso_apply {A B : GComplex k} (φ : GComplex.Hom A B)
    (hφ : φ.QuasiIso) (ξ : A.H) :
    hEquivOfQuasiIso φ hφ ξ = φ.mapH ξ :=
  rfl

/-- A quasi-isomorphism preserves and reflects membership in `Hdeg h q`. -/
theorem mapH_mem_Hdeg_iff {A B : GComplex k} (φ : GComplex.Hom A B) (hφ : φ.QuasiIso)
    {h q : ℤ} {ξ : A.H} :
    φ.mapH ξ ∈ B.Hdeg h q ↔ ξ ∈ A.Hdeg h q := by
  constructor
  · intro hmem
    have hproj : φ.mapH (A.HProj (h, q) ξ) = φ.mapH ξ := by
      rw [φ.mapH_HProj, hProj_of_mem_Hdeg B hmem]
    have heq : A.HProj (h, q) ξ = ξ := hφ.1 hproj
    rw [← heq]
    exact A.HProj_mem (h, q) ξ
  · exact φ.mapH_mem_Hdeg

/-- Bidegree cohomology `k`-linear equivalence induced by a quasi-isomorphism. -/
def hdegEquivOfQuasiIso {A B : GComplex k} (φ : GComplex.Hom A B) (hφ : φ.QuasiIso)
    (h q : ℤ) : A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  LinearEquiv.ofBijective
    (φ.mapH.restrict fun _ hξ => φ.mapH_mem_Hdeg hξ)
    ⟨fun x y hxy => Subtype.ext (hφ.1 (congrArg Subtype.val hxy)),
     fun ⟨η, hη⟩ => by
       obtain ⟨ξ, hξ⟩ := hφ.2 η
       refine ⟨⟨A.HProj (h, q) ξ, A.HProj_mem (h, q) ξ⟩, Subtype.ext ?_⟩
       change φ.mapH (A.HProj (h, q) ξ) = η
       rw [φ.mapH_HProj, hξ, hProj_of_mem_Hdeg B hη]⟩

@[simp] theorem hdegEquivOfQuasiIso_apply {A B : GComplex k} (φ : GComplex.Hom A B)
    (hφ : φ.QuasiIso) (h q : ℤ) (ξ : A.Hdeg h q) :
    (hdegEquivOfQuasiIso φ hφ h q ξ : B.H) = φ.mapH ξ.val :=
  rfl

/-- `CohGE n` is invariant under quasi-isomorphisms. -/
theorem cohGE_iff_of_quasiIso {A B : GComplex k} (φ : GComplex.Hom A B) (hφ : φ.QuasiIso)
    (n : ℤ) : A.CohGE n ↔ B.CohGE n :=
  ⟨fun hA => GComplex.CohGE.of_surjective φ hφ.2 hA,
   fun hB => GComplex.CohGE.of_injective φ hφ.1 hB⟩

/-- Vanishing of a bidegree cohomology subspace transfers across a quasi-isomorphism. -/
theorem hdeg_eq_bot_iff_of_quasiIso {A B : GComplex k} (φ : GComplex.Hom A B)
    (hφ : φ.QuasiIso) (h q : ℤ) : A.Hdeg h q = ⊥ ↔ B.Hdeg h q = ⊥ := by
  let e := hdegEquivOfQuasiIso φ hφ h q
  constructor
  · intro hA
    rw [Submodule.eq_bot_iff] at hA ⊢
    intro η hη
    have hpre : (e.symm ⟨η, hη⟩ : A.H) = 0 := hA _ (e.symm ⟨η, hη⟩).property
    have hzero : e.symm ⟨η, hη⟩ = 0 := Subtype.ext hpre
    have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨η, hη⟩)
    rw [hzero, e.map_zero] at h1
    exact h1.symm
  · intro hB
    rw [Submodule.eq_bot_iff] at hB ⊢
    intro ξ hξ
    exact hφ.1 (by rw [map_zero]; exact hB _ (φ.mapH_mem_Hdeg hξ))

/-- A pair of mutually inverse chain maps has bijective underlying linear maps. -/
theorem bijective_of_hom_inv {A B : GComplex k} (f : GComplex.Hom A B) (g : GComplex.Hom B A)
    (hgf : g.comp f = GComplex.Hom.id A) (hfg : f.comp g = GComplex.Hom.id B) :
    Function.Bijective f.f :=
  ⟨Function.LeftInverse.injective fun x =>
      LinearMap.congr_fun (congrArg GComplex.Hom.f hgf) x,
   Function.RightInverse.surjective fun y =>
      LinearMap.congr_fun (congrArg GComplex.Hom.f hfg) y⟩

/-- A strict bimodule morphism is an objectwise quasi-isomorphism if every component is. -/
def ObjectwiseQuasiIso {C D : DGCat k} {P Q : Bimodule C D} (φ : Bimodule.Hom P Q) : Prop :=
  ∀ c d, (φ.app c d).QuasiIso

/-- A strict bimodule morphism is objectwise bijective if every component linear map is. -/
def ObjectwiseBijective {C D : DGCat k} {P Q : Bimodule C D} (φ : Bimodule.Hom P Q) : Prop :=
  ∀ c d, Function.Bijective (φ.app c d).f

/-- Every objectwise bijective bimodule morphism is an objectwise quasi-isomorphism. -/
theorem ObjectwiseBijective.toQuasiIso {C D : DGCat k} {P Q : Bimodule C D}
    {φ : Bimodule.Hom P Q} (hφ : ObjectwiseBijective φ) : ObjectwiseQuasiIso φ :=
  fun c d => (φ.app c d).quasiIso_of_bijective (hφ c d)

/-- Strict isomorphism of dg bimodules, carrying mutually inverse `Bimodule.Hom` maps. -/
structure BimoduleIso {C D : DGCat k} (P Q : Bimodule C D) where
  /-- Forward strict bimodule map. -/
  toHom : Bimodule.Hom P Q
  /-- Inverse strict bimodule map. -/
  invHom : Bimodule.Hom Q P
  /-- Left cancellation `invHom ∘ toHom = id`. -/
  inv_comp_to : invHom.comp toHom = Bimodule.Hom.id P
  /-- Right cancellation `toHom ∘ invHom = id`. -/
  to_comp_inv : toHom.comp invHom = Bimodule.Hom.id Q

namespace BimoduleIso

variable {C D E : DGCat k}

/-- Two strict bimodule isomorphisms with the same forward map are equal. -/
@[ext] theorem ext {P Q : Bimodule C D} {e₁ e₂ : BimoduleIso P Q}
    (h : e₁.toHom = e₂.toHom) : e₁ = e₂ := by
  have hinv : e₁.invHom = e₂.invHom := by
    calc
      e₁.invHom = e₁.invHom.comp (Bimodule.Hom.id Q) := (Bimodule.Hom.comp_id _).symm
      _ = e₁.invHom.comp (e₂.toHom.comp e₂.invHom) := by rw [e₂.to_comp_inv]
      _ = (e₁.invHom.comp e₁.toHom).comp e₂.invHom := by rw [← h, Bimodule.Hom.comp_assoc]
      _ = e₂.invHom := by rw [e₁.inv_comp_to, Bimodule.Hom.id_comp]
  cases e₁
  cases e₂
  simp only [mk.injEq]
  exact ⟨h, hinv⟩

/-- Identity strict bimodule isomorphism. -/
def refl (P : Bimodule C D) : BimoduleIso P P where
  toHom := Bimodule.Hom.id P
  invHom := Bimodule.Hom.id P
  inv_comp_to := Bimodule.Hom.id_comp _
  to_comp_inv := Bimodule.Hom.id_comp _

/-- Inverse of a strict bimodule isomorphism. -/
def symm {P Q : Bimodule C D} (e : BimoduleIso P Q) : BimoduleIso Q P where
  toHom := e.invHom
  invHom := e.toHom
  inv_comp_to := e.to_comp_inv
  to_comp_inv := e.inv_comp_to

/-- Vertical composition of strict bimodule isomorphisms. -/
def trans {P Q R : Bimodule C D} (e₁ : BimoduleIso P Q) (e₂ : BimoduleIso Q R) :
    BimoduleIso P R where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  inv_comp_to := by
    rw [Bimodule.Hom.comp_assoc, ← Bimodule.Hom.comp_assoc e₂.invHom e₂.toHom,
      e₂.inv_comp_to, Bimodule.Hom.id_comp, e₁.inv_comp_to]
  to_comp_inv := by
    rw [Bimodule.Hom.comp_assoc, ← Bimodule.Hom.comp_assoc e₁.toHom e₁.invHom,
      e₁.to_comp_inv, Bimodule.Hom.id_comp, e₂.to_comp_inv]

/-- Horizontal bar composition of two strict bimodule isomorphisms. -/
def tensor {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (eP : BimoduleIso P P') (eQ : BimoduleIso Q Q') :
    BimoduleIso (P.tensor Q) (P'.tensor Q') where
  toHom := eP.toHom.tensor eQ.toHom
  invHom := eP.invHom.tensor eQ.invHom
  inv_comp_to := by
    rw [Bimodule.Hom.tensor_comp, eP.inv_comp_to, eQ.inv_comp_to, Bimodule.Hom.tensor_id]
  to_comp_inv := by
    rw [Bimodule.Hom.tensor_comp, eP.to_comp_inv, eQ.to_comp_inv, Bimodule.Hom.tensor_id]

/-- Upgrade any objectwise bijective bimodule map to a strict bimodule isomorphism. -/
def ofBijective {P Q : Bimodule C D} (φ : Bimodule.Hom P Q) (hφ : ObjectwiseBijective φ) :
    BimoduleIso P Q where
  toHom := φ
  invHom := φ.inverse hφ
  inv_comp_to := Bimodule.Hom.ext fun c d x => (φ.app c d).inverse_apply (hφ c d) x
  to_comp_inv := Bimodule.Hom.ext fun c d x => (φ.app c d).apply_inverse (hφ c d) x

/-- Every strict bimodule isomorphism is objectwise bijective. -/
theorem toHom_bijective {P Q : Bimodule C D} (e : BimoduleIso P Q) :
    ObjectwiseBijective e.toHom :=
  fun c d =>
    bijective_of_hom_inv (e.toHom.app c d) (e.invHom.app c d)
      (GComplex.Hom.ext <| LinearMap.ext fun x =>
        congrArg (fun ψ : Bimodule.Hom P P => (ψ.app c d).f x) e.inv_comp_to)
      (GComplex.Hom.ext <| LinearMap.ext fun x =>
        congrArg (fun ψ : Bimodule.Hom Q Q => (ψ.app c d).f x) e.to_comp_inv)

/-- Every strict bimodule isomorphism is an objectwise quasi-isomorphism. -/
theorem toHom_quasiIso {P Q : Bimodule C D} (e : BimoduleIso P Q) :
    ObjectwiseQuasiIso e.toHom :=
  e.toHom_bijective.toQuasiIso

/-- Objectwise total cohomology equivalence of a strict bimodule isomorphism. -/
def hEquiv {P Q : Bimodule C D} (e : BimoduleIso P Q) (c : C.Obj) (d : D.Obj) :
    (P.obj c d).H ≃ₗ[k] (Q.obj c d).H :=
  hEquivOfQuasiIso (e.toHom.app c d) (e.toHom_quasiIso c d)

/-- Objectwise bidegree cohomology equivalence of a strict bimodule isomorphism. -/
def hdegEquiv {P Q : Bimodule C D} (e : BimoduleIso P Q) (c : C.Obj) (d : D.Obj) (h q : ℤ) :
    (P.obj c d).Hdeg h q ≃ₗ[k] (Q.obj c d).Hdeg h q :=
  hdegEquivOfQuasiIso (e.toHom.app c d) (e.toHom_quasiIso c d) h q

@[simp] theorem hEquiv_apply {P Q : Bimodule C D} (e : BimoduleIso P Q)
    (c : C.Obj) (d : D.Obj) (ξ : (P.obj c d).H) :
    e.hEquiv c d ξ = (e.toHom.app c d).mapH ξ := rfl

@[simp] theorem hEquiv_symm_apply {P Q : Bimodule C D} (e : BimoduleIso P Q)
    (c : C.Obj) (d : D.Obj) (η : (Q.obj c d).H) :
    (e.hEquiv c d).symm η = (e.invHom.app c d).mapH η := by
  apply (e.hEquiv c d).injective
  rw [LinearEquiv.apply_symm_apply, hEquiv_apply, ← GComplex.Hom.mapH_comp]
  have hcomp : (e.toHom.app c d).comp (e.invHom.app c d) = GComplex.Hom.id (Q.obj c d) :=
    GComplex.Hom.ext <| LinearMap.ext fun x =>
      congrArg (fun ψ : Bimodule.Hom Q Q => (ψ.app c d).f x) e.to_comp_inv
  rw [hcomp, GComplex.Hom.mapH_id]

end BimoduleIso

end HomologicalInfrastructure

/-! ## 1. Horizontal Bar Composition & Functorial Map Package -/

section HorizontalBarComposition

variable {k : Type} [CommRing k]

/-! ### 1a. Right-module mapping cone & right-variable quasi-isomorphism invariance -/

section RightModuleBarCone

variable {C : DGCat k} {M M' : C.RightModule}

/-- Inclusion of the target right module into `RightModule.cone φ` at each object. -/
private def coneRightI (φ : M.Hom M') (c : C.Obj) :
    (M'.obj c).V →ₗ[k] ((RightModule.cone φ).obj c).V :=
  LinearMap.inr k (M.obj c).V (M'.obj c).V

/-- Inclusion of the shifted source right module into `RightModule.cone φ` at each object. -/
private def coneRightJ (φ : M.Hom M') (c : C.Obj) :
    (M.obj c).V →ₗ[k] ((RightModule.cone φ).obj c).V :=
  LinearMap.inl k (M.obj c).V (M'.obj c).V

/-- First projection from `RightModule.cone φ` to the shifted source right module. -/
private def coneRightP (φ : M.Hom M') (c : C.Obj) :
    ((RightModule.cone φ).obj c).V →ₗ[k] (M.obj c).V :=
  LinearMap.fst k (M.obj c).V (M'.obj c).V

/-- Second projection from `RightModule.cone φ` to the target right module. -/
private def coneRightQ (φ : M.Hom M') (c : C.Obj) :
    ((RightModule.cone φ).obj c).V →ₗ[k] (M'.obj c).V :=
  LinearMap.snd k (M.obj c).V (M'.obj c).V

/-- Bar-level inclusion of `barTensor M' L` into `barTensor (RightModule.cone φ) L`. -/
private def barConeRightI (φ : M.Hom M') (L : C.LeftModule) :
    (barTensor M' L).V →ₗ[k] (barTensor (RightModule.cone φ) L).V :=
  barMapFirst (M := M') (M' := RightModule.cone φ) (coneRightI φ) L

/-- Bar-level inclusion of `barTensor M L` into `barTensor (RightModule.cone φ) L`. -/
private def barConeRightJ (φ : M.Hom M') (L : C.LeftModule) :
    (barTensor M L).V →ₗ[k] (barTensor (RightModule.cone φ) L).V :=
  barMapFirst (M := M) (M' := RightModule.cone φ) (coneRightJ φ) L

/-- Bar-level first projection `barTensor (RightModule.cone φ) L → barTensor M L`. -/
private def barConeRightP (φ : M.Hom M') (L : C.LeftModule) :
    (barTensor (RightModule.cone φ) L).V →ₗ[k] (barTensor M L).V :=
  barMapFirst (M := RightModule.cone φ) (M' := M) (coneRightP φ) L

/-- Bar-level second projection `barTensor (RightModule.cone φ) L → barTensor M' L`. -/
private def barConeRightQ (φ : M.Hom M') (L : C.LeftModule) :
    (barTensor (RightModule.cone φ) L).V →ₗ[k] (barTensor M' L).V :=
  barMapFirst (M := RightModule.cone φ) (M' := M') (coneRightQ φ) L

private theorem barMapFirst_eq_barMapRight (φ : M.Hom M') (L : C.LeftModule) :
    barMapFirst (M := M) (M' := M') (fun c => (φ.app c).f) L = (barMapRight φ L).f := by
  refine barTensor_ext fun s y => ?_
  rw [barMapFirst_incl]
  change barLayerIncl M' L s (mapFirstLayerW (fun c => (φ.app c).f) (barT L s) y) =
    barMapRV φ L (barLayerIncl M L s y)
  rw [barMapRV_incl]
  refine congrArg (barLayerIncl M' L s) ?_
  refine LinearMap.congr_fun
    (layerW_ext (M := M) (W := barT L s)
      (f := mapFirstLayerW (fun c => (φ.app c).f) (barT L s))
      (g := mapRLayerW φ (barT L s)) fun c m t => ?_) y
  rw [mapFirstLayerW_gen, mapRLayerW_gen]

private theorem barConeRightI_d (φ : M.Hom M') (L : C.LeftModule) (w : (barTensor M' L).V) :
    (barTensor (RightModule.cone φ) L).d (barConeRightI φ L w) =
      barConeRightI φ L ((barTensor M' L).d w) := by
  have h := LinearMap.congr_fun (barMapFirst_d (M := M') (M' := RightModule.cone φ)
    (coneRightI φ) (fun _ => 0) (coneRightI φ)
    (fun c y => by
      change (GComplex.cone (φ.app c)).d (0, y) = (0, 0) + (0, (M'.obj c).d y)
      rw [GComplex.cone_d_apply, map_zero, neg_zero, map_zero, zero_add]
      exact (zero_add _).symm)
    (fun c y => by
      change (GComplex.cone (φ.app c)).sgn (0, y) = (0, (M'.obj c).sgn y)
      rw [GComplex.cone_sgn_apply, map_zero, neg_zero])
    (fun a b y f => by
      change (0, M'.actR a b y f) =
        TensorProduct.lift (M.coneAct M' a b) (((0, y) : (M.obj b).V × (M'.obj b).V) ⊗ₜ[k] f)
      rw [TensorProduct.lift.tmul, RightModule.coneAct_apply]
      exact Prod.ext (by simp [RightModule.actR]) rfl)
    L) w
  have hzero : barMapFirst (M := M') (M' := RightModule.cone φ) (fun _ => 0) L w = 0 := by
    have h0 := barMapFirst_smul (M := M') (M' := RightModule.cone φ) (0 : k) (coneRightI φ) L
    have hz : (0 : k) • coneRightI φ = fun _ => 0 := funext fun _ => zero_smul k _
    rw [hz] at h0
    rw [h0, zero_smul, LinearMap.zero_apply]
  simpa only [barConeRightI, LinearMap.comp_apply, LinearMap.add_apply, hzero, zero_add] using h

private theorem barConeRightJ_d (φ : M.Hom M') (L : C.LeftModule) (z : (barTensor M L).V) :
    (barTensor (RightModule.cone φ) L).d (barConeRightJ φ L z) =
      barConeRightI φ L ((barMapRight φ L).f z) - barConeRightJ φ L ((barTensor M L).d z) := by
  have h := LinearMap.congr_fun (barMapFirst_d (M := M) (M' := RightModule.cone φ)
    (coneRightJ φ) (fun c => coneRightI φ c ∘ₗ (φ.app c).f) (fun c => -coneRightJ φ c)
    (fun c x => by
      simp only [coneRightJ, coneRightI, LinearMap.comp_apply]
      change (GComplex.cone (φ.app c)).d (x, 0) =
        ((0, (φ.app c).f x) : (M.obj c).V × (M'.obj c).V) + -((M.obj c).d x, 0)
      rw [GComplex.cone_d_apply, map_zero, add_zero]
      exact Prod.ext (by simp) (by simp))
    (fun c x => by
      simp only [coneRightJ]
      change (GComplex.cone (φ.app c)).sgn (x, 0) = -((M.obj c).sgn x, (0 : (M'.obj c).V))
      rw [GComplex.cone_sgn_apply, map_zero]
      exact Prod.ext rfl neg_zero.symm)
    (fun a b x f => by
      simp only [coneRightJ]
      change -(M.actR a b x f, (0 : (M'.obj a).V)) =
        TensorProduct.lift (M.coneAct M' a b) ((-(x, (0 : (M'.obj b).V))) ⊗ₜ[k] f)
      rw [TensorProduct.lift.tmul, Prod.neg_mk, neg_zero, RightModule.coneAct_apply]
      exact Prod.ext (by simp [RightModule.actR]) (by simp [RightModule.actR]))
    L) z
  have hcomp : barMapFirst (M := M) (M' := RightModule.cone φ)
      (fun c => coneRightI φ c ∘ₗ (φ.app c).f) L z =
      barConeRightI φ L ((barMapRight φ L).f z) := by
    rw [← barMapFirst_eq_barMapRight, barConeRightI, ← LinearMap.comp_apply, barMapFirst_comp]
  have hneg : barMapFirst (M := M) (M' := RightModule.cone φ)
      (fun c => -coneRightJ φ c) L ((barTensor M L).d z) =
      -barConeRightJ φ L ((barTensor M L).d z) := by
    have hsmul := barMapFirst_smul (M := M) (M' := RightModule.cone φ) (-1 : k) (coneRightJ φ) L
    have hpi : (-1 : k) • coneRightJ φ = fun c => -coneRightJ φ c :=
      funext fun c => neg_one_smul k (coneRightJ φ c)
    rw [hpi] at hsmul
    rw [hsmul, neg_one_smul, LinearMap.neg_apply]
    rfl
  rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, hcomp, hneg] at h
  exact h.trans (sub_eq_add_neg _ _).symm

private theorem barConeRightP_d (φ : M.Hom M') (L : C.LeftModule)
    (u : (barTensor (RightModule.cone φ) L).V) :
    (barTensor M L).d (barConeRightP φ L u) =
      -barConeRightP φ L ((barTensor (RightModule.cone φ) L).d u) := by
  have h := LinearMap.congr_fun (barMapFirst_d (M := RightModule.cone φ) (M' := M)
    (coneRightP φ) (fun _ => 0) (fun c => -coneRightP φ c)
    (fun c p => by
      obtain ⟨x, y⟩ := p
      change (M.obj c).d x = 0 + -((GComplex.cone (φ.app c)).d (x, y)).1
      rw [GComplex.cone_d_apply, zero_add, neg_neg])
    (fun c p => by
      obtain ⟨x, y⟩ := p
      change (M.obj c).sgn x = -((GComplex.cone (φ.app c)).sgn (x, y)).1
      rw [GComplex.cone_sgn_apply, neg_neg])
    (fun a b p f => by
      obtain ⟨x, y⟩ := p
      change -(TensorProduct.lift (M.coneAct M' a b)
          (((x, y) : (M.obj b).V × (M'.obj b).V) ⊗ₜ[k] f)).1 =
        M.actR a b (-x) f
      rw [TensorProduct.lift.tmul, RightModule.coneAct_apply]
      simp [RightModule.actR])
    L) u
  have hzero : barMapFirst (M := RightModule.cone φ) (M' := M) (fun _ => 0) L u = 0 := by
    have h0 := barMapFirst_smul (M := RightModule.cone φ) (M' := M) (0 : k) (coneRightP φ) L
    have hz : (0 : k) • coneRightP φ = fun _ => 0 := funext fun _ => zero_smul k _
    rw [hz] at h0
    rw [h0, zero_smul, LinearMap.zero_apply]
  have hneg : barMapFirst (M := RightModule.cone φ) (M' := M)
      (fun c => -coneRightP φ c) L ((barTensor (RightModule.cone φ) L).d u) =
      -barConeRightP φ L ((barTensor (RightModule.cone φ) L).d u) := by
    have hsmul := barMapFirst_smul (M := RightModule.cone φ) (M' := M) (-1 : k) (coneRightP φ) L
    have hpi : (-1 : k) • coneRightP φ = fun c => -coneRightP φ c :=
      funext fun c => neg_one_smul k (coneRightP φ c)
    rw [hpi] at hsmul
    rw [hsmul, neg_one_smul, LinearMap.neg_apply]
    rfl
  simpa only [barConeRightP, LinearMap.comp_apply, LinearMap.add_apply, hzero, zero_add,
    hneg] using h

private theorem barConeRightP_J (φ : M.Hom M') (L : C.LeftModule) (z : (barTensor M L).V) :
    barConeRightP φ L (barConeRightJ φ L z) = z := by
  change (barMapFirst (coneRightP φ) L ∘ₗ barMapFirst (coneRightJ φ) L) z = z
  rw [barMapFirst_comp]
  exact (LinearMap.congr_fun
    (barMapFirst_congr (M := M) (M' := M) (g' := fun _ => LinearMap.id) (fun _ _ => rfl) L) z).trans
    (LinearMap.congr_fun (barMapFirst_id M L) z)

private theorem barConeRightP_I (φ : M.Hom M') (L : C.LeftModule) (w : (barTensor M' L).V) :
    barConeRightP φ L (barConeRightI φ L w) = 0 := by
  change (barMapFirst (coneRightP φ) L ∘ₗ barMapFirst (coneRightI φ) L) w = 0
  rw [barMapFirst_comp]
  have h0 := barMapFirst_smul (M := M') (M' := M) (0 : k) (fun _ => 0) L
  have hz : (fun c => coneRightP φ c ∘ₗ coneRightI φ c) = (0 : k) • (fun _ => 0) := by
    funext c; ext x; simp [coneRightP, coneRightI]; rfl
  rw [hz, h0, zero_smul, LinearMap.zero_apply]

private theorem barConeRightQ_I (φ : M.Hom M') (L : C.LeftModule) (w : (barTensor M' L).V) :
    barConeRightQ φ L (barConeRightI φ L w) = w := by
  change (barMapFirst (coneRightQ φ) L ∘ₗ barMapFirst (coneRightI φ) L) w = w
  rw [barMapFirst_comp]
  exact (LinearMap.congr_fun
    (barMapFirst_congr (M := M') (M' := M') (g' := fun _ => LinearMap.id)
      (fun _ _ => rfl) L) w).trans
    (LinearMap.congr_fun (barMapFirst_id M' L) w)

private theorem barConeRight_decomp (φ : M.Hom M') (L : C.LeftModule)
    (u : (barTensor (RightModule.cone φ) L).V) :
    barConeRightJ φ L (barConeRightP φ L u) + barConeRightI φ L (barConeRightQ φ L u) = u := by
  change (barMapFirst (coneRightJ φ) L ∘ₗ barMapFirst (coneRightP φ) L) u +
    (barMapFirst (coneRightI φ) L ∘ₗ barMapFirst (coneRightQ φ) L) u = u
  rw [barMapFirst_comp, barMapFirst_comp, ← LinearMap.add_apply, ← barMapFirst_add]
  exact (LinearMap.congr_fun
    (barMapFirst_congr (M := RightModule.cone φ) (M' := RightModule.cone φ)
      (g' := fun _ => LinearMap.id)
      (fun _ p => Prod.ext (add_zero p.1) (zero_add p.2)) L) u).trans
    (LinearMap.congr_fun (barMapFirst_id (RightModule.cone φ) L) u)

/-- Exactness criterion for right-module bar maps via acyclicity of `barTensor (cone φ) L`. -/
theorem barMapRight_quasiIso_of_cone (φ : M.Hom M') (L : C.LeftModule)
    (hcone : (barTensor (RightModule.cone φ) L).Acyclic) :
    (barMapRight φ L).QuasiIso := by
  refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun ξ hξ => ?_), fun η => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := GComplex.exists_cls ξ
    rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at hξ
    obtain ⟨w, hw⟩ := hξ
    have hJ : (barTensor (RightModule.cone φ) L).d (barConeRightJ φ L z) =
        barConeRightI φ L ((barMapRight φ L).f z) := by
      simpa only [hz, map_zero, sub_zero] using barConeRightJ_d φ L z
    have hu : (barTensor (RightModule.cone φ) L).d
        (barConeRightJ φ L z - barConeRightI φ L w) = 0 := by
      rw [map_sub, hJ, barConeRightI_d, hw, sub_self]
    obtain ⟨u, hu'⟩ := hcone.cycle_bounds _ hu
    have hP : (barTensor M L).d (barConeRightP φ L u) = -z := by
      simpa only [hu', map_sub, barConeRightP_J, barConeRightP_I, sub_zero] using
        barConeRightP_d φ L u
    refine (GComplex.cls_eq_zero_iff_exists _ z hz).mpr ⟨-barConeRightP φ L u, ?_⟩
    rw [map_neg, hP, neg_neg]
  · obtain ⟨w, hw, rfl⟩ := GComplex.exists_cls η
    obtain ⟨u, hu⟩ := hcone.cycle_bounds (barConeRightI φ L w)
      (by rw [barConeRightI_d, hw, map_zero])
    have hp : (barTensor M L).d (barConeRightP φ L u) = 0 := by
      simpa only [hu, barConeRightP_I, neg_zero] using barConeRightP_d φ L u
    have hJ : (barTensor (RightModule.cone φ) L).d (barConeRightJ φ L (barConeRightP φ L u)) =
        barConeRightI φ L ((barMapRight φ L).f (barConeRightP φ L u)) := by
      simpa only [hp, map_zero, sub_zero] using barConeRightJ_d φ L (barConeRightP φ L u)
    have he := congrArg (barTensor (RightModule.cone φ) L).d (barConeRight_decomp φ L u)
    rw [map_add, hJ, barConeRightI_d, ← map_add, hu] at he
    have hw' : (barMapRight φ L).f (barConeRightP φ L u) +
        (barTensor M' L).d (barConeRightQ φ L u) = w :=
      Function.LeftInverse.injective (barConeRightQ_I φ L) he
    exact ⟨(barTensor M L).cls (barConeRightP φ L u) hp,
      ((barMapRight φ L).mapH_cls _ hp).trans
        (GComplex.cls_eq_of_sub_eq_d _ hw ((barMapRight φ L).map_closed hp)
          (barConeRightQ φ L u) (eq_sub_of_add_eq' hw')).symm⟩

/-- Over a field, the direct-sum two-sided bar preserves objectwise quasi-isomorphisms in the
right module variable for arbitrary left modules. -/
theorem barMapRight_quasiIso {K : Type} [Field K] {D : DGCat K}
    {A B : D.RightModule} (φ : A.Hom B) (L : D.LeftModule)
    (hφ : ∀ c, (φ.app c).QuasiIso) : (barMapRight φ L).QuasiIso :=
  barMapRight_quasiIso_of_cone φ L
    (barTensor_acyclic_right (RightModule.cone φ) L (fun c => (φ.app c).acyclic_cone (hφ c)))

/-- Over a field, horizontal bar composition `φ.tensor ψ` of two objectwise quasi-isomorphisms of
dg bimodules is again an objectwise quasi-isomorphism. -/
theorem hom_tensor_quasiIso {K : Type} [Field K] {C D E : DGCat K}
    {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q')
    (hφ : ObjectwiseQuasiIso φ) (hψ : ObjectwiseQuasiIso ψ) :
    ObjectwiseQuasiIso (φ.tensor ψ) := fun c e =>
  quasiIso_comp
    (barMap_quasiIso (Q.right e) (φ.left c) fun d => hφ c d)
    (barMapRight_quasiIso (ψ.right e) (P'.left c) fun d => hψ d e)

end RightModuleBarCone

/-! ### 1b. Functoriality, whiskering, residual actions on cohomology, and left-unit bridge -/

variable {C D E : DGCat k}

/-- Left whiskering `id_P ⊗ ψ` on a horizontal bar composite. -/
def leftWhisker (P : Bimodule C D) {Q Q' : Bimodule D E} (ψ : Bimodule.Hom Q Q') :
    Bimodule.Hom (P.tensor Q) (P.tensor Q') :=
  (Bimodule.Hom.id P).tensor ψ

/-- Right whiskering `φ ⊗ id_Q` on a horizontal bar composite. -/
def rightWhisker {P P' : Bimodule C D} (φ : Bimodule.Hom P P') (Q : Bimodule D E) :
    Bimodule.Hom (P.tensor Q) (P'.tensor Q) :=
  φ.tensor (Bimodule.Hom.id Q)

/-- Left whiskering preserves identities. -/
@[simp] theorem leftWhisker_id (P : Bimodule C D) (Q : Bimodule D E) :
    leftWhisker P (Bimodule.Hom.id Q) = Bimodule.Hom.id (P.tensor Q) :=
  Bimodule.Hom.tensor_id P Q

/-- Right whiskering preserves identities. -/
@[simp] theorem rightWhisker_id (P : Bimodule C D) (Q : Bimodule D E) :
    rightWhisker (Bimodule.Hom.id P) Q = Bimodule.Hom.id (P.tensor Q) :=
  Bimodule.Hom.tensor_id P Q

/-- Left whiskering preserves vertical composition. -/
theorem leftWhisker_comp (P : Bimodule C D) {Q₀ Q₁ Q₂ : Bimodule D E}
    (ψ₁ : Bimodule.Hom Q₀ Q₁) (ψ₂ : Bimodule.Hom Q₁ Q₂) :
    leftWhisker P (ψ₂.comp ψ₁) = (leftWhisker P ψ₂).comp (leftWhisker P ψ₁) := by
  rw [leftWhisker, leftWhisker, leftWhisker, Bimodule.Hom.tensor_comp, Bimodule.Hom.id_comp]

/-- Right whiskering preserves vertical composition. -/
theorem rightWhisker_comp {P₀ P₁ P₂ : Bimodule C D} (Q : Bimodule D E)
    (φ₁ : Bimodule.Hom P₀ P₁) (φ₂ : Bimodule.Hom P₁ P₂) :
    rightWhisker (φ₂.comp φ₁) Q = (rightWhisker φ₂ Q).comp (rightWhisker φ₁ Q) := by
  rw [rightWhisker, rightWhisker, rightWhisker, Bimodule.Hom.tensor_comp, Bimodule.Hom.id_comp]

/-- Horizontal composition decomposes in either order as a composite of left and right
whiskerings. -/
theorem hom_tensor_eq_whiskers {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q') :
    φ.tensor ψ = (leftWhisker P' ψ).comp (rightWhisker φ Q) ∧
      φ.tensor ψ = (rightWhisker φ Q').comp (leftWhisker P ψ) := by
  constructor
  · rw [leftWhisker, rightWhisker, Bimodule.Hom.tensor_comp, Bimodule.Hom.id_comp,
      Bimodule.Hom.comp_id]
  · rw [leftWhisker, rightWhisker, Bimodule.Hom.tensor_comp, Bimodule.Hom.comp_id,
      Bimodule.Hom.id_comp]

/-- On cohomology, horizontal composition satisfies strict bifunctoriality and interchange. -/
theorem hom_tensor_mapH_comp {P₀ P₁ P₂ : Bimodule C D} {Q₀ Q₁ Q₂ : Bimodule D E}
    (φ₁ : Bimodule.Hom P₀ P₁) (φ₂ : Bimodule.Hom P₁ P₂)
    (ψ₁ : Bimodule.Hom Q₀ Q₁) (ψ₂ : Bimodule.Hom Q₁ Q₂)
    (c : C.Obj) (e : E.Obj) (ξ : (tensorObj P₀ Q₀ c e).H) :
    ((φ₂.tensor ψ₂).app c e).mapH (((φ₁.tensor ψ₁).app c e).mapH ξ) =
      (((φ₂.comp φ₁).tensor (ψ₂.comp ψ₁)).app c e).mapH ξ := by
  rw [← GComplex.Hom.mapH_comp]
  exact GComplex.Hom.mapH_congr (fun x => tensorMap_comp φ₁ φ₂ ψ₁ ψ₂ c e x) ξ

/-- On cohomology, left and right whiskerings commute. -/
theorem hom_tensor_mapH_interchange {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q')
    (c : C.Obj) (e : E.Obj) (ξ : (tensorObj P Q c e).H) :
    ((leftWhisker P' ψ).app c e).mapH (((rightWhisker φ Q).app c e).mapH ξ) =
      ((rightWhisker φ Q').app c e).mapH (((leftWhisker P ψ).app c e).mapH ξ) := by
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
  have h := Bimodule.Hom.tensor_interchange φ ψ
  exact GComplex.Hom.mapH_congr
    (fun x => congrArg (fun χ : Bimodule.Hom (P.tensor Q) (P'.tensor Q') => (χ.app c e).f x) h) ξ

/-- A closed arrow `g : E(e, f)` of bidegree `(0, 0)` induces a chain map on `tensorObj P Q c -`
via the residual left action `barActL`. -/
def barActLClosedHom (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) (e f : E.Obj)
    (g : (E.Hom e f).V) (hg_deg : g ∈ (E.Hom e f).deg 0 0) (hg_d : (E.Hom e f).d g = 0) :
    GComplex.Hom (tensorObj P Q c e) (tensorObj P Q c f) where
  f := P.barActL Q c e f g
  comm := LinearMap.ext fun x => by
    change P.barActL Q c e f g ((tensorObj P Q c e).d x) =
      (tensorObj P Q c f).d (P.barActL Q c e f g x)
    rw [P.d_barActL Q c e f g x, hg_d, map_zero, LinearMap.zero_apply, zero_add,
      (E.Hom e f).sgn_deg 0 0 g hg_deg, Int.negOnePow_zero, Units.val_one, one_smul]
  deg_le h q x hx := P.barActL_mem Q c e f hg_deg hx (zero_add h) (zero_add q)

/-- A closed arrow `f : C(a, b)` of bidegree `(0, 0)` induces a chain map on `tensorObj P Q - e`
via the residual right action `barActR`. -/
def barActRClosedHom (P : Bimodule C D) (Q : Bimodule D E) (a b : C.Obj) (e : E.Obj)
    (f : (C.Hom a b).V) (hf_deg : f ∈ (C.Hom a b).deg 0 0) (hf_d : (C.Hom a b).d f = 0) :
    GComplex.Hom (tensorObj P Q b e) (tensorObj P Q a e) where
  f := (P.barActR (Q.right e) a b).flip f
  comm := LinearMap.ext fun x => by
    change P.barActR (Q.right e) a b ((barTensor (Q.right e) (P.left b)).d x) f =
      (barTensor (Q.right e) (P.left a)).d (P.barActR (Q.right e) a b x f)
    rw [P.d_barActR (Q.right e) a b x f, hf_d, map_zero, add_zero]
  deg_le h q x hx := P.barActR_mem (Q.right e) a b hx hf_deg (add_zero h) (add_zero q)

/-- Residual closed left and right actions commute strictly as chain maps on `tensorObj P Q`. -/
theorem barActLClosedHom_comm_barActRClosedHom (P : Bimodule C D) (Q : Bimodule D E)
    (a b : C.Obj) (e f : E.Obj)
    (g : (E.Hom e f).V) (hg_deg : g ∈ (E.Hom e f).deg 0 0) (hg_d : (E.Hom e f).d g = 0)
    (h : (C.Hom a b).V) (hh_deg : h ∈ (C.Hom a b).deg 0 0) (hh_d : (C.Hom a b).d h = 0) :
    (barActLClosedHom P Q a e f g hg_deg hg_d).comp
        (barActRClosedHom P Q a b e h hh_deg hh_d) =
      (barActRClosedHom P Q a b f h hh_deg hh_d).comp
        (barActLClosedHom P Q b e f g hg_deg hg_d) :=
  GComplex.Hom.ext <| LinearMap.ext fun x => P.barActL_barActR Q a b e f g x h

/-- Horizontal bimodule maps commute with the closed residual left action on cohomology. -/
theorem hom_tensor_mapH_barActL {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q')
    (c : C.Obj) (e f : E.Obj)
    (g : (E.Hom e f).V) (hg_deg : g ∈ (E.Hom e f).deg 0 0) (hg_d : (E.Hom e f).d g = 0)
    (ξ : (tensorObj P Q c e).H) :
    ((φ.tensor ψ).app c f).mapH ((barActLClosedHom P Q c e f g hg_deg hg_d).mapH ξ) =
      (barActLClosedHom P' Q' c e f g hg_deg hg_d).mapH (((φ.tensor ψ).app c e).mapH ξ) := by
  change (tensorMap φ ψ c f).mapH ((barActLClosedHom P Q c e f g hg_deg hg_d).mapH ξ) =
    (barActLClosedHom P' Q' c e f g hg_deg hg_d).mapH ((tensorMap φ ψ c e).mapH ξ)
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
  exact GComplex.Hom.mapH_congr (fun x => tensorMap_natural_left φ ψ c e f g x) ξ

/-- Horizontal bimodule maps commute with the closed residual right action on cohomology. -/
theorem hom_tensor_mapH_barActR {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q')
    (a b : C.Obj) (e : E.Obj)
    (h : (C.Hom a b).V) (hh_deg : h ∈ (C.Hom a b).deg 0 0) (hh_d : (C.Hom a b).d h = 0)
    (ξ : (tensorObj P Q b e).H) :
    ((φ.tensor ψ).app a e).mapH ((barActRClosedHom P Q a b e h hh_deg hh_d).mapH ξ) =
      (barActRClosedHom P' Q' a b e h hh_deg hh_d).mapH (((φ.tensor ψ).app b e).mapH ξ) := by
  change (tensorMap φ ψ a e).mapH ((barActRClosedHom P Q a b e h hh_deg hh_d).mapH ξ) =
    (barActRClosedHom P' Q' a b e h hh_deg hh_d).mapH ((tensorMap φ ψ b e).mapH ξ)
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
  exact GComplex.Hom.mapH_congr (fun x => tensorMap_natural_right φ ψ a b e x h) ξ

/-- The residual left action acts directly on the first factor of a length-zero `barPair`. -/
theorem barActL_pair (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) (e f : E.Obj)
    (d : D.Obj) (g : (E.Hom e f).V) (q : (Q.obj d e).V) (p : (P.obj c d).V) :
    P.barActL Q c e f g ((barPair (Q.right e) (P.left c) d).f (q ⊗ₜ[k] p)) =
      (barPair (Q.right f) (P.left c) d).f ((Q.left d).actL e f g q ⊗ₜ[k] p) := by
  change barMapFirst (M := Q.right e) (M' := Q.right f)
      (fun d' => (Q.left d').actL e f g) (P.left c)
      (barLayerIncl (Q.right e) (P.left c) 0 (layerGen (Q.right e) (barT (P.left c) 0) d q p)) = _
  rw [barMapFirst_incl, mapFirstLayerW_gen]
  rfl

/-- The residual right action acts directly on the final factor of a length-zero `barPair`. -/
theorem barActR_pair (P : Bimodule C D) (Q : Bimodule D E) (a b : C.Obj) (e : E.Obj)
    (d : D.Obj) (q : (Q.obj d e).V) (p : (P.obj b d).V) (h : (C.Hom a b).V) :
    P.barActR (Q.right e) a b ((barPair (Q.right e) (P.left b) d).f (q ⊗ₜ[k] p)) h =
      (barPair (Q.right e) (P.left a) d).f (q ⊗ₜ[k] (P.right d).actR a b p h) := by
  change barMapV false (Q.right e) (L := P.left b) (L' := P.left a)
      (fun d' => ((P.right d').actR a b).flip h)
      (barLayerIncl (Q.right e) (P.left b) 0 (layerGen (Q.right e) (barT (P.left b) 0) d q p)) = _
  erw [barMapV_incl, mapLayerW_gen, par_false]
  rfl

/-- Naturality of the objectwise diagonal left unit `Bimodule.leftUnit` with respect to
left whiskering `(Hom.id (diagonal C)).tensor ψ`. -/
theorem leftUnit_natural_leftWhisker {P P' : Bimodule C D} (ψ : Bimodule.Hom P P')
    (c : C.Obj) (d : D.Obj) (x : (tensorObj (diagonal C) P c d).V) :
    (leftUnit P' c d).f (((leftWhisker (diagonal C) ψ).app c d).f x) =
      (ψ.app c d).f ((leftUnit P c d).f x) := by
  suffices h : (leftUnit P' c d).f ∘ₗ ((leftWhisker (diagonal C) ψ).app c d).f =
      (ψ.app c d).f ∘ₗ (leftUnit P c d).f from LinearMap.congr_fun h x
  refine tensorWord_ext fun s a p y => ?_
  change (yonedaAug (P'.right d) c).f
      (((leftWhisker (diagonal C) ψ).app c d).f
        (tensorWord (diagonal C) P c d s a p y)) =
    (ψ.app c d).f ((yonedaAug (P.right d) c).f
      (tensorWord (diagonal C) P c d s a p y))
  rw [leftWhisker, Bimodule.Hom.tensor_word]
  unfold tensorWord
  change yonedaAugV (P'.right d) c (barLayerIncl (P'.right d) ((diagonal C).left c) s _) =
    (ψ.app c d).f (yonedaAugV (P.right d) c (barLayerIncl (P.right d) ((diagonal C).left c) s _))
  erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
  rcases s with _ | s
  · change yonedaAug0 (P'.right d) c
        (layerGen (P'.right d) (C.yoneda c).obj a ((ψ.app a d).f p) y) =
      (ψ.app c d).f (yonedaAug0 (P.right d) c (layerGen (P.right d) (C.yoneda c).obj a p y))
    rw [yonedaAug0_gen, yonedaAug0_gen]
    exact (ψ.natural_right c a d p y).symm
  · simp only [yonedaAugLayer, LinearMap.zero_apply, map_zero]

/-- Canonical cohomology equivalence for the diagonal left unit `diagonal C ⊗ P ≃ P`. -/
def leftUnitHEquiv (P : Bimodule C D) (c : C.Obj) (d : D.Obj) :
    (tensorObj (diagonal C) P c d).H ≃ₗ[k] (P.obj c d).H :=
  hEquivOfQuasiIso (leftUnit P c d) (leftUnit_quasiIso P c d)

/-- Bidegree cohomology equivalence for the diagonal left unit `diagonal C ⊗ P ≃ P`. -/
def leftUnitHdegEquiv (P : Bimodule C D) (c : C.Obj) (d : D.Obj) (h q : ℤ) :
    (tensorObj (diagonal C) P c d).Hdeg h q ≃ₗ[k] (P.obj c d).Hdeg h q :=
  hdegEquivOfQuasiIso (leftUnit P c d) (leftUnit_quasiIso P c d) h q

/-- On cohomology, `leftUnitHEquiv` is strictly natural in `ψ : Bimodule.Hom P P'`. -/
theorem leftUnitHEquiv_natural {P P' : Bimodule C D} (ψ : Bimodule.Hom P P')
    (c : C.Obj) (d : D.Obj) (ξ : (tensorObj (diagonal C) P c d).H) :
    leftUnitHEquiv P' c d (((leftWhisker (diagonal C) ψ).app c d).mapH ξ) =
      (ψ.app c d).mapH (leftUnitHEquiv P c d ξ) := by
  change (leftUnit P' c d).mapH ((tensorMap (Bimodule.Hom.id (diagonal C)) ψ c d).mapH ξ) =
    (ψ.app c d).mapH ((leftUnit P c d).mapH ξ)
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
  exact GComplex.Hom.mapH_congr (leftUnit_natural_leftWhisker ψ c d) ξ

/-- Bundled horizontal dg-bimodule composition and functoriality package unifying `BarCompose`
and `BarComposeMap`. -/
structure BarCompositionFunctorialityPackage (P : Bimodule C D) (Q : Bimodule D E) where
  /-- The composite strict dg bimodule `P ⊗_D Q`. -/
  composite : Bimodule C E
  /-- Objectwise identification with `tensorObj P Q`. -/
  obj_eq : ∀ c e, composite.obj c e = tensorObj P Q c e
  /-- Residual left action on the composite satisfies the Leibniz rule. -/
  left_leibniz : ∀ c e f a x,
    (tensorObj P Q c f).d (P.barActL Q c e f a x) =
      P.barActL Q c e f ((E.Hom e f).d a) x +
        P.barActL Q c e f ((E.Hom e f).sgn a) ((tensorObj P Q c e).d x)
  /-- Residual right action on the composite satisfies the Leibniz rule. -/
  right_leibniz : ∀ a b e x f,
    (tensorObj P Q a e).d (P.barActR (Q.right e) a b x f) =
      P.barActR (Q.right e) a b ((tensorObj P Q b e).d x) f +
        P.barActR (Q.right e) a b ((tensorObj P Q b e).sgn x) ((C.Hom a b).d f)
  /-- Strict commutativity of the two residual exterior actions. -/
  actions_commute : ∀ a b e f g x h,
    P.barActL Q a e f g (P.barActR (Q.right e) a b x h) =
      P.barActR (Q.right f) a b (P.barActL Q b e f g x) h
  /-- Horizontal composition preserves identity bimodule maps. -/
  tensor_id_eq : (Bimodule.Hom.id P).tensor (Bimodule.Hom.id Q) = Bimodule.Hom.id (P.tensor Q)

namespace BarCompositionFunctorialityPackage

/-- Canonical horizontal bar composition package for any composable pair `(P, Q)`. -/
def ofBimodules (P : Bimodule C D) (Q : Bimodule D E) :
    BarCompositionFunctorialityPackage P Q where
  composite := P.tensor Q
  obj_eq := P.tensor_obj Q
  left_leibniz := P.d_barActL Q
  right_leibniz := fun a b e x f => P.d_barActR (Q.right e) a b x f
  actions_commute := P.barActL_barActR Q
  tensor_id_eq := Bimodule.Hom.tensor_id P Q

end BarCompositionFunctorialityPackage

/-- Over a field `K`, bundled quasi-isomorphism preservation package for horizontal composition
of bimodule maps `φ : P → P'` and `ψ : Q → Q'`. -/
structure BarCompositionQuasiIsoPackage {K : Type} [Field K] {C D E : DGCat K}
    {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q') where
  /-- Horizontal composite map `φ ⊗ ψ : P ⊗ Q → P' ⊗ Q'`. -/
  compositeHom : Bimodule.Hom (P.tensor Q) (P'.tensor Q')
  /-- Identification with `φ.tensor ψ`. -/
  compositeHom_eq : compositeHom = φ.tensor ψ
  /-- Objectwise quasi-isomorphism witness. -/
  quasiIso : ObjectwiseQuasiIso compositeHom
  /-- Objectwise total cohomology equivalence. -/
  hEquiv : ∀ c e, (tensorObj P Q c e).H ≃ₗ[K] (tensorObj P' Q' c e).H
  /-- Objectwise bidegree cohomology equivalence. -/
  hdegEquiv : ∀ c e h q, (tensorObj P Q c e).Hdeg h q ≃ₗ[K] (tensorObj P' Q' c e).Hdeg h q
  /-- `CohGE` invariance across `φ ⊗ ψ`. -/
  cohGE_iff : ∀ c e n, (tensorObj P Q c e).CohGE n ↔ (tensorObj P' Q' c e).CohGE n

namespace BarCompositionQuasiIsoPackage

/-- Construct the quasi-isomorphism preservation package from objectwise quasi-isomorphisms
`φ` and `ψ` over a field `K`. -/
def ofQuasiIsos {K : Type} [Field K] {C D E : DGCat K}
    {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q')
    (hφ : ObjectwiseQuasiIso φ) (hψ : ObjectwiseQuasiIso ψ) :
    BarCompositionQuasiIsoPackage φ ψ where
  compositeHom := φ.tensor ψ
  compositeHom_eq := rfl
  quasiIso := hom_tensor_quasiIso φ ψ hφ hψ
  hEquiv c e := hEquivOfQuasiIso ((φ.tensor ψ).app c e) (hom_tensor_quasiIso φ ψ hφ hψ c e)
  hdegEquiv c e h q :=
    hdegEquivOfQuasiIso ((φ.tensor ψ).app c e) (hom_tensor_quasiIso φ ψ hφ hψ c e) h q
  cohGE_iff c e n :=
    cohGE_iff_of_quasiIso ((φ.tensor ψ).app c e) (hom_tensor_quasiIso φ ψ hφ hψ c e) n

end BarCompositionQuasiIsoPackage

end HorizontalBarComposition

/-! ## 2. Linear & Differential Bar Reassociation and Mac Lane Coherence Package -/

section BarReassociationCoherence

variable {k : Type} [CommRing k] {C D E F G H₀ : DGCat k}

/-! ### 2a. Bridging `BarReassociateLinear`, `BarReassociate`, and `BarCoherence` -/

/-- The explicit recursive unnesting map `BarReassociate.unnestV` from `BarReassociateLinear`
coincides with the linear Fubini equivalence `barAssocLinear` and the dg chain associator
`barAssoc`. -/
theorem unnestV_eq_barAssocLinear (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (x : (tensorObj (P.tensor Q) R c f).V) :
    BarReassociate.unnestV P Q R c f x = barAssocLinear P Q R c f x := by
  obtain ⟨y, rfl⟩ := BarReassociate.assocV_surjective P Q R c f x
  have h1 := LinearMap.congr_fun (BarReassociate.unnestV_assocV P Q R c f) y
  have h2 : barAssocLinear P Q R c f (BarReassociate.assocV P Q R c f y) = y :=
    barAssoc_inv_apply P Q R c f y
  exact h1.trans h2.symm

/-- The forward dg bar associator agrees elementwise with the explicit recursive `unnestV`. -/
theorem barAssoc_eq_unnestV (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (x : (tensorObj (P.tensor Q) R c f).V) :
    (barAssoc P Q R c f).f x = BarReassociate.unnestV P Q R c f x :=
  (unnestV_eq_barAssocLinear P Q R c f x).symm

/-- Reassociation as a strict isomorphism of dg bimodules
`((P ⊗ Q) ⊗ R) ≅ (P ⊗ (Q ⊗ R))`. -/
def associatorIso (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F) :
    BimoduleIso ((P.tensor Q).tensor R) (P.tensor (Q.tensor R)) where
  toHom := associatorHom P Q R
  invHom := associatorInvHom P Q R
  inv_comp_to := associatorInvHom_inv P Q R
  to_comp_inv := associatorHom_inv P Q R

/-- Action of `associatorInvHom` on iterated length-zero `barPair` cut inputs. -/
theorem associatorInvHom_pair_pair (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (d : D.Obj) (e : E.Obj)
    (r : (R.obj e f).V) (q : (Q.obj d e).V) (p : (P.obj c d).V) :
    ((associatorInvHom P Q R).app c f).f
        ((barPair ((Q.tensor R).right f) (P.left c) d).f
          ((barPair (R.right f) (Q.left d) e).f (r ⊗ₜ[k] q) ⊗ₜ[k] p)) =
      (barPair (R.right f) ((P.tensor Q).left c) e).f
        (r ⊗ₜ[k] (barPair (Q.right e) (P.left c) d).f (q ⊗ₜ[k] p)) :=
  associatorInv_word P Q R c f 0 d 0 e r q p

/-- Action of `associatorHom` on iterated length-zero `barPair` cut inputs. -/
theorem associatorHom_pair_pair (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (d : D.Obj) (e : E.Obj)
    (r : (R.obj e f).V) (q : (Q.obj d e).V) (p : (P.obj c d).V) :
    ((associatorHom P Q R).app c f).f
        ((barPair (R.right f) ((P.tensor Q).left c) e).f
          (r ⊗ₜ[k] (barPair (Q.right e) (P.left c) d).f (q ⊗ₜ[k] p))) =
      (barPair ((Q.tensor R).right f) (P.left c) d).f
        ((barPair (R.right f) (Q.left d) e).f (r ⊗ₜ[k] q) ⊗ₜ[k] p) := by
  rw [← associatorInvHom_pair_pair P Q R c f d e r q p]
  exact barAssoc_inv_apply P Q R c f _

/-- Round-trip cancellation of `associatorHom` on arbitrary reassociated words. -/
theorem associatorHom_word_roundtrip (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (t : ℕ) (d : D.Obj) (s : ℕ) (e : E.Obj)
    (r : (R.obj e f).V) (q : (barT (Q.left d) s e).V) (p : (barT (P.left c) t d).V) :
    ((associatorHom P Q R).app c f).f
        (tensorWord (P.tensor Q) R c f s e r
          (mapT false (L := Q.left d) (L' := (P.tensor Q).left c)
            (BarReassociate.assocInsert P Q c t d p) s e q)) =
      tensorWord P (Q.tensor R) c f t d (tensorWord Q R d f s e r q) p := by
  rw [← associatorInv_word P Q R c f t d s e r q p]
  exact barAssoc_inv_apply P Q R c f _

/-- The associator is a natural isomorphism of strict bimodules: the inverse-direction
naturality square and forward-direction naturality square simultaneously hold on `H` and
`Hdeg h q`. -/
def associatorHEquiv (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) :
    (tensorObj (P.tensor Q) R c f).H ≃ₗ[k] (tensorObj P (Q.tensor R) c f).H :=
  (associatorIso P Q R).hEquiv c f

/-- Bidegree cohomology equivalence induced by `associatorHom`. -/
def associatorHdegEquiv (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (h q : ℤ) :
    (tensorObj (P.tensor Q) R c f).Hdeg h q ≃ₗ[k] (tensorObj P (Q.tensor R) c f).Hdeg h q :=
  (associatorIso P Q R).hdegEquiv c f h q

/-- Naturality of `associatorHEquiv` in all three bimodule morphisms. -/
theorem associatorHEquiv_natural
    {P P' : Bimodule C D} {Q Q' : Bimodule D E} {R R' : Bimodule E F}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q') (χ : Bimodule.Hom R R')
    (c : C.Obj) (f : F.Obj) (ξ : (tensorObj (P.tensor Q) R c f).H) :
    associatorHEquiv P' Q' R' c f ((((φ.tensor ψ).tensor χ).app c f).mapH ξ) =
      ((φ.tensor (ψ.tensor χ)).app c f).mapH (associatorHEquiv P Q R c f ξ) := by
  change ((associatorHom P' Q' R').app c f).mapH ((((φ.tensor ψ).tensor χ).app c f).mapH ξ) =
    ((φ.tensor (ψ.tensor χ)).app c f).mapH (((associatorHom P Q R).app c f).mapH ξ)
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
  have h := associatorHom_natural φ ψ χ
  exact GComplex.Hom.mapH_congr
    (fun x => congrArg (fun ω => (ω.app c f).f x) h) ξ

/-- Naturality of `associatorHdegEquiv` in all three bimodule morphisms. -/
theorem associatorHdegEquiv_natural
    {P P' : Bimodule C D} {Q Q' : Bimodule D E} {R R' : Bimodule E F}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q') (χ : Bimodule.Hom R R')
    (c : C.Obj) (f : F.Obj) (h q : ℤ) (ξ : (tensorObj (P.tensor Q) R c f).Hdeg h q) :
    (associatorHdegEquiv P' Q' R' c f h q
        ⟨(((φ.tensor ψ).tensor χ).app c f).mapH ξ.val,
          (((φ.tensor ψ).tensor χ).app c f).mapH_mem_Hdeg ξ.property⟩ :
        (tensorObj P' (Q'.tensor R') c f).H) =
      ((φ.tensor (ψ.tensor χ)).app c f).mapH (associatorHdegEquiv P Q R c f h q ξ).val :=
  associatorHEquiv_natural φ ψ χ c f ξ.val

/-! ### 2b. Mac Lane Pentagon, Four-Fold Naturality, and Five-Fold Associahedron Coherence -/

/-- The Mac Lane pentagon holds strictly as an equality of composed `BimoduleIso`s. -/
theorem associatorIso_pentagon (P : Bimodule C D) (Q : Bimodule D E)
    (R : Bimodule E F) (S : Bimodule F G) :
    (associatorIso (P.tensor Q) R S).trans (associatorIso P Q (R.tensor S)) =
      (((associatorIso P Q R).tensor (BimoduleIso.refl S)).trans
        (associatorIso P (Q.tensor R) S)).trans
        ((BimoduleIso.refl P).tensor (associatorIso Q R S)) :=
  BimoduleIso.ext (by
    change (associatorHom P Q (R.tensor S)).comp (associatorHom (P.tensor Q) R S) =
      ((Bimodule.Hom.id P).tensor (associatorHom Q R S)).comp
        ((associatorHom P (Q.tensor R) S).comp
          ((associatorHom P Q R).tensor (Bimodule.Hom.id S)))
    exact associatorHom_pentagon P Q R S)

/-- Canonical four-fold left-to-right reassociation isomorphism
`(((P ⊗ Q) ⊗ R) ⊗ S) ≅ (P ⊗ (Q ⊗ (R ⊗ S)))`. -/
def assoc4Iso (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F) (S : Bimodule F G) :
    BimoduleIso (((P.tensor Q).tensor R).tensor S) (P.tensor (Q.tensor (R.tensor S))) :=
  (associatorIso (P.tensor Q) R S).trans (associatorIso P Q (R.tensor S))

/-- The four-fold reassociation isomorphism is strictly natural in all four bimodule maps. -/
theorem assoc4Hom_natural
    {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    {R R' : Bimodule E F} {S S' : Bimodule F G}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q')
    (χ : Bimodule.Hom R R') (ω : Bimodule.Hom S S') :
    (assoc4Iso P' Q' R' S').toHom.comp (((φ.tensor ψ).tensor χ).tensor ω) =
      (φ.tensor (ψ.tensor (χ.tensor ω))).comp (assoc4Iso P Q R S).toHom := by
  change ((associatorHom P' Q' (R'.tensor S')).comp (associatorHom (P'.tensor Q') R' S')).comp
      (((φ.tensor ψ).tensor χ).tensor ω) =
    (φ.tensor (ψ.tensor (χ.tensor ω))).comp
      ((associatorHom P Q (R.tensor S)).comp (associatorHom (P.tensor Q) R S))
  rw [Bimodule.Hom.comp_assoc, associatorHom_natural (φ.tensor ψ) χ ω,
    ← Bimodule.Hom.comp_assoc, associatorHom_natural φ ψ (χ.tensor ω),
    Bimodule.Hom.comp_assoc]

/-- Pentagon coherence on total cohomology `H`. -/
theorem associatorHEquiv_pentagon (P : Bimodule C D) (Q : Bimodule D E)
    (R : Bimodule E F) (S : Bimodule F G) (c : C.Obj) (g : G.Obj)
    (ξ : (tensorObj ((P.tensor Q).tensor R) S c g).H) :
    associatorHEquiv P Q (R.tensor S) c g (associatorHEquiv (P.tensor Q) R S c g ξ) =
      ((leftWhisker P (associatorHom Q R S)).app c g).mapH
        (associatorHEquiv P (Q.tensor R) S c g
          (((rightWhisker (associatorHom P Q R) S).app c g).mapH ξ)) := by
  change ((associatorHom P Q (R.tensor S)).app c g).mapH
      (((associatorHom (P.tensor Q) R S).app c g).mapH ξ) =
    (((Bimodule.Hom.id P).tensor (associatorHom Q R S)).app c g).mapH
      (((associatorHom P (Q.tensor R) S).app c g).mapH
        ((((associatorHom P Q R).tensor (Bimodule.Hom.id S)).app c g).mapH ξ))
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
  have h := associatorHom_pentagon P Q R S
  exact GComplex.Hom.mapH_congr
    (fun x => congrArg (fun ω => (ω.app c g).f x) h) ξ

/-- Mac Lane's five-fold associahedron (`K₅`) coherence: the outer-first (4-step) and
inner-first (6-step) reassociation routes from `((((P ⊗ Q) ⊗ R) ⊗ S) ⊗ T)` to
`(P ⊗ (Q ⊗ (R ⊗ (S ⊗ T))))` agree strictly as `Bimodule.Hom`s. -/
theorem associatorHom_associahedron5 (P : Bimodule C D) (Q : Bimodule D E)
    (R : Bimodule E F) (S : Bimodule F G) (T : Bimodule G H₀) :
    (associatorHom P Q (R.tensor (S.tensor T))).comp
        (((Bimodule.Hom.id (P.tensor Q)).tensor (associatorHom R S T)).comp
          ((associatorHom (P.tensor Q) (R.tensor S) T).comp
            ((associatorHom (P.tensor Q) R S).tensor (Bimodule.Hom.id T)))) =
      ((Bimodule.Hom.id P).tensor
          ((Bimodule.Hom.id Q).tensor (associatorHom R S T))).comp
        (((Bimodule.Hom.id P).tensor (associatorHom Q (R.tensor S) T)).comp
          ((associatorHom P (Q.tensor (R.tensor S)) T).comp
            ((((Bimodule.Hom.id P).tensor (associatorHom Q R S)).tensor
                (Bimodule.Hom.id T)).comp
              (((associatorHom P (Q.tensor R) S).tensor (Bimodule.Hom.id T)).comp
                ((((associatorHom P Q R).tensor (Bimodule.Hom.id S)).tensor
                  (Bimodule.Hom.id T))))))) := by
  have hL :
      ((Bimodule.Hom.id (P.tensor Q)).tensor (associatorHom R S T)).comp
        ((associatorHom (P.tensor Q) (R.tensor S) T).comp
          ((associatorHom (P.tensor Q) R S).tensor (Bimodule.Hom.id T))) =
      (associatorHom (P.tensor Q) R (S.tensor T)).comp
        (associatorHom ((P.tensor Q).tensor R) S T) :=
    (associatorHom_pentagon (P.tensor Q) R S T).symm
  have hNat1 :
      ((associatorHom P Q R).tensor (Bimodule.Hom.id (S.tensor T))).comp
        (associatorHom ((P.tensor Q).tensor R) S T) =
      (associatorHom (P.tensor (Q.tensor R)) S T).comp
        ((((associatorHom P Q R).tensor (Bimodule.Hom.id S)).tensor (Bimodule.Hom.id T))) := by
    have hn := associatorHom_natural (associatorHom P Q R) (Bimodule.Hom.id S) (Bimodule.Hom.id T)
    rw [Bimodule.Hom.tensor_id] at hn
    exact hn.symm
  have hPent3 :
      ((Bimodule.Hom.id P).tensor (associatorHom Q R (S.tensor T))).comp
        ((Bimodule.Hom.id P).tensor (associatorHom (Q.tensor R) S T)) =
      ((Bimodule.Hom.id P).tensor ((Bimodule.Hom.id Q).tensor (associatorHom R S T))).comp
        (((Bimodule.Hom.id P).tensor (associatorHom Q (R.tensor S) T)).comp
          ((Bimodule.Hom.id P).tensor ((associatorHom Q R S).tensor (Bimodule.Hom.id T)))) := by
    rw [← leftWhisker, ← leftWhisker, ← leftWhisker_comp, associatorHom_pentagon Q R S T,
      leftWhisker_comp, leftWhisker_comp]
    rfl
  have hNat2 :
      ((Bimodule.Hom.id P).tensor ((associatorHom Q R S).tensor (Bimodule.Hom.id T))).comp
        (associatorHom P ((Q.tensor R).tensor S) T) =
      (associatorHom P (Q.tensor (R.tensor S)) T).comp
        (((Bimodule.Hom.id P).tensor (associatorHom Q R S)).tensor (Bimodule.Hom.id T)) :=
    (associatorHom_natural (Bimodule.Hom.id P) (associatorHom Q R S) (Bimodule.Hom.id T)).symm
  rw [hL, ← Bimodule.Hom.comp_assoc, associatorHom_pentagon P Q R (S.tensor T)]
  rw [Bimodule.Hom.comp_assoc, Bimodule.Hom.comp_assoc, hNat1]
  rw [← Bimodule.Hom.comp_assoc (associatorHom P (Q.tensor R) (S.tensor T)),
    associatorHom_pentagon P (Q.tensor R) S T]
  calc
    ((Bimodule.Hom.id P).tensor (associatorHom Q R (S.tensor T))).comp
        ((((Bimodule.Hom.id P).tensor (associatorHom (Q.tensor R) S T)).comp
          ((associatorHom P ((Q.tensor R).tensor S) T).comp
            ((associatorHom P (Q.tensor R) S).tensor (Bimodule.Hom.id T)))).comp
          (((associatorHom P Q R).tensor (Bimodule.Hom.id S)).tensor (Bimodule.Hom.id T)))
      = (((Bimodule.Hom.id P).tensor (associatorHom Q R (S.tensor T))).comp
          ((Bimodule.Hom.id P).tensor (associatorHom (Q.tensor R) S T))).comp
        ((associatorHom P ((Q.tensor R).tensor S) T).comp
          (((associatorHom P (Q.tensor R) S).tensor (Bimodule.Hom.id T)).comp
            (((associatorHom P Q R).tensor (Bimodule.Hom.id S)).tensor (Bimodule.Hom.id T)))) := by
        simp only [Bimodule.Hom.comp_assoc]
    _ = ((Bimodule.Hom.id P).tensor ((Bimodule.Hom.id Q).tensor (associatorHom R S T))).comp
        (((Bimodule.Hom.id P).tensor (associatorHom Q (R.tensor S) T)).comp
          ((((Bimodule.Hom.id P).tensor ((associatorHom Q R S).tensor (Bimodule.Hom.id T))).comp
            (associatorHom P ((Q.tensor R).tensor S) T)).comp
            (((associatorHom P (Q.tensor R) S).tensor (Bimodule.Hom.id T)).comp
              (((associatorHom P Q R).tensor (Bimodule.Hom.id S)).tensor
                (Bimodule.Hom.id T))))) := by
        rw [hPent3]
        simp only [Bimodule.Hom.comp_assoc]
    _ = _ := by
        rw [hNat2]
        simp only [Bimodule.Hom.comp_assoc]

/-- Bundled linear/differential bar reassociation and Mac Lane coherence package unifying
`BarReassociateLinear`, `BarReassociate`, and `BarCoherence`. -/
structure BarReassociationCoherencePackage (P : Bimodule C D) (Q : Bimodule D E)
    (R : Bimodule E F) (S : Bimodule F G) where
  /-- Strict bimodule associator isomorphism `((P ⊗ Q) ⊗ R) ≅ (P ⊗ (Q ⊗ R))`. -/
  assocPQR : BimoduleIso ((P.tensor Q).tensor R) (P.tensor (Q.tensor R))
  /-- Strict bimodule associator isomorphism `((Q ⊗ R) ⊗ S) ≅ (Q ⊗ (R ⊗ S))`. -/
  assocQRS : BimoduleIso ((Q.tensor R).tensor S) (Q.tensor (R.tensor S))
  /-- Strict four-fold reassociation isomorphism `(((P ⊗ Q) ⊗ R) ⊗ S) ≅ (P ⊗ (Q ⊗ (R ⊗ S)))`. -/
  assocPQRS : BimoduleIso (((P.tensor Q).tensor R).tensor S) (P.tensor (Q.tensor (R.tensor S)))
  /-- Explicit identification with `barAssocLinear` and `unnestV`. -/
  linear_eq_unnest : ∀ c f x,
    (assocPQR.toHom.app c f).f x = BarReassociate.unnestV P Q R c f x
  /-- Strict Mac Lane pentagon identity on `Bimodule.Hom`. -/
  pentagon :
    (associatorHom P Q (R.tensor S)).comp (associatorHom (P.tensor Q) R S) =
      ((Bimodule.Hom.id P).tensor (associatorHom Q R S)).comp
        ((associatorHom P (Q.tensor R) S).comp
          ((associatorHom P Q R).tensor (Bimodule.Hom.id S)))
  /-- Strict inverse Mac Lane pentagon identity on `Bimodule.Hom`. -/
  pentagon_inv :
    (associatorInvHom (P.tensor Q) R S).comp (associatorInvHom P Q (R.tensor S)) =
      ((associatorInvHom P Q R).tensor (Bimodule.Hom.id S)).comp
        ((associatorInvHom P (Q.tensor R) S).comp
          ((Bimodule.Hom.id P).tensor (associatorInvHom Q R S)))
  /-- Objectwise total cohomology equivalence for `((P ⊗ Q) ⊗ R) ≃ (P ⊗ (Q ⊗ R))`. -/
  hEquivPQR : ∀ c f, (tensorObj (P.tensor Q) R c f).H ≃ₗ[k] (tensorObj P (Q.tensor R) c f).H
  /-- Objectwise bidegree cohomology equivalence for `((P ⊗ Q) ⊗ R) ≃ (P ⊗ (Q ⊗ R))`. -/
  hdegEquivPQR : ∀ c f h q,
    (tensorObj (P.tensor Q) R c f).Hdeg h q ≃ₗ[k] (tensorObj P (Q.tensor R) c f).Hdeg h q
  /-- `CohGE` invariance under reassociation. -/
  cohGE_iff : ∀ c f n, (tensorObj (P.tensor Q) R c f).CohGE n ↔
    (tensorObj P (Q.tensor R) c f).CohGE n

namespace BarReassociationCoherencePackage

/-- Canonical reassociation coherence package for four composable bimodules `(P, Q, R, S)`. -/
def ofQuadruple (P : Bimodule C D) (Q : Bimodule D E)
    (R : Bimodule E F) (S : Bimodule F G) :
    BarReassociationCoherencePackage P Q R S where
  assocPQR := associatorIso P Q R
  assocQRS := associatorIso Q R S
  assocPQRS := assoc4Iso P Q R S
  linear_eq_unnest := barAssoc_eq_unnestV P Q R
  pentagon := associatorHom_pentagon P Q R S
  pentagon_inv := associatorInvHom_pentagon P Q R S
  hEquivPQR := associatorHEquiv P Q R
  hdegEquivPQR := associatorHdegEquiv P Q R
  cohGE_iff c f n := cohGE_iff_of_quasiIso (barAssoc P Q R c f) (barAssoc_quasiIso P Q R c f) n

end BarReassociationCoherencePackage

end BarReassociationCoherence

/-! ## 3. Bar-Tail Eilenberg–Zilber Symmetric Monoidal Shuffle Package -/

section BarTailShuffleMonoidal

variable {k : Type} [CommRing k]

/-! ### 3a. Total bar-tail pushforwards and strict inverse associators -/

/-- `DGFunctor.pushTail` commutes with the noncyclic bar-tail face differential `barTailFace`. -/
theorem pushTail_face {C C' : DGCat k} (F : DGFunctor C C')
    {L : C.LeftModule} {L' : C'.LeftModule}
    (φ : L.Hom (F.restrictLeft L')) (a : C.Obj) (z : (barTailInternal L a).V) :
    (F.pushTail φ a).f (barTailFace L a z) =
      barTailFace L' (F.obj a) ((F.pushTail φ a).f z) := by
  suffices h : (F.pushTail φ a).f ∘ₗ barTailFace L a =
      barTailFace L' (F.obj a) ∘ₗ (F.pushTail φ a).f from LinearMap.congr_fun h z
  refine GComplex.sum_ext (A := fun n => barT L n a) fun n y => ?_
  change (F.pushTail φ a).f (barTailFace L a (barTailIncl L a n y)) =
    barTailFace L' (F.obj a) ((F.pushTail φ a).f (barTailIncl L a n y))
  rcases n with _ | n
  · rw [barTailFace_incl_zero, map_zero, F.pushTail_incl, barTailFace_incl_zero]
  · rw [barTailFace_incl_succ, F.pushTail_incl, F.pushTail_incl, barTailFace_incl_succ,
      F.pushBarT_face]

/-- Upgrade `DGFunctor.pushTail` from `barTailInternal` to a genuine chain map on `barTailTotal`,
respecting both the internal differential and `barTailFace`. -/
def pushTailTotal {C C' : DGCat k} (F : DGFunctor C C')
    {L : C.LeftModule} {L' : C'.LeftModule}
    (φ : L.Hom (F.restrictLeft L')) (a : C.Obj) :
    GComplex.Hom (barTailTotal L a) (barTailTotal L' (F.obj a)) where
  f := (F.pushTail φ a).f
  comm := LinearMap.ext fun z => by
    change (F.pushTail φ a).f ((barTailInternal L a).d z + barTailFace L a z) =
      (barTailInternal L' (F.obj a)).d ((F.pushTail φ a).f z) +
        barTailFace L' (F.obj a) ((F.pushTail φ a).f z)
    rw [map_add, (F.pushTail φ a).comm_apply z, pushTail_face F φ a z]
  deg_le h q z hz := (F.pushTail φ a).deg_le h q hz

/-- Strict identity law for `pushTailTotal`. -/
theorem pushTailTotal_id {C : DGCat k} (L : C.LeftModule) (a : C.Obj) :
    pushTailTotal (DGFunctor.id C) (DGFunctor.idLeftHom L) a =
      GComplex.Hom.id (barTailTotal L a) := by
  refine GComplex.Hom.ext (GComplex.sum_ext (A := fun n => barT L n a) fun n y => ?_)
  change ((DGFunctor.id C).pushTail (DGFunctor.idLeftHom L) a).f (barTailIncl L a n y) =
    barTailIncl L a n y
  rw [DGFunctor.pushTail_incl, DGFunctor.pushBarT_id]
  rfl

/-- Strict composition law for `pushTailTotal`. -/
theorem pushTailTotal_comp {C D E : DGCat k} (F : DGFunctor C D) (G : DGFunctor D E)
    {L : C.LeftModule} {L' : D.LeftModule} {L'' : E.LeftModule}
    (φ : L.Hom (F.restrictLeft L')) (ψ : L'.Hom (G.restrictLeft L'')) (a : C.Obj) :
    (pushTailTotal G ψ (F.obj a)).comp (pushTailTotal F φ a) =
      pushTailTotal (G.compFunctor F) (DGFunctor.compLeftHom F G φ ψ) a := by
  refine GComplex.Hom.ext (GComplex.sum_ext (A := fun n => barT L n a) fun n y => ?_)
  change (G.pushTail ψ (F.obj a)).f ((F.pushTail φ a).f (barTailIncl L a n y)) =
    ((G.compFunctor F).pushTail (DGFunctor.compLeftHom F G φ ψ) a).f (barTailIncl L a n y)
  rw [F.pushTail_incl, G.pushTail_incl, (G.compFunctor F).pushTail_incl,
    DGFunctor.pushBarT_comp]
  rfl

/-- `tensorAssoc` and `tensorAssocInv` cancel on the left. -/
@[simp] theorem tensorAssocInv_comp_tensorAssoc (A B C : GComplex k) :
    (GComplex.tensorAssocInv A B C).comp (GComplex.tensorAssoc A B C) =
      GComplex.Hom.id ((A.tensor B).tensor C) := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun xy z => ?_)
  let l := ((GComplex.tensorAssocInv A B C).comp (GComplex.tensorAssoc A B C)).f ∘ₗ
    (TensorProduct.mk k (A.tensor B).V C.V).flip z
  let r := (TensorProduct.mk k (A.tensor B).V C.V).flip z
  suffices h : l = r from LinearMap.congr_fun h xy
  exact TensorProduct.ext' fun _ _ => rfl

/-- `tensorAssoc` and `tensorAssocInv` cancel on the right. -/
@[simp] theorem tensorAssoc_comp_tensorAssocInv (A B C : GComplex k) :
    (GComplex.tensorAssoc A B C).comp (GComplex.tensorAssocInv A B C) =
      GComplex.Hom.id (A.tensor (B.tensor C)) := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun x yz => ?_)
  let l := ((GComplex.tensorAssoc A B C).comp (GComplex.tensorAssocInv A B C)).f ∘ₗ
    TensorProduct.mk k A.V (B.tensor C).V x
  let r := TensorProduct.mk k A.V (B.tensor C).V x
  suffices h : l = r from LinearMap.congr_fun h yz
  exact TensorProduct.ext' fun _ _ => rfl

/-- Cancellation `tensorAssoc (tensorAssocInv x) = x` on elements. -/
theorem tensorAssoc_apply_inv (A B C : GComplex k) (x : (A.tensor (B.tensor C)).V) :
    (GComplex.tensorAssoc A B C).f ((GComplex.tensorAssocInv A B C).f x) = x :=
  LinearMap.congr_fun (congrArg GComplex.Hom.f (tensorAssoc_comp_tensorAssocInv A B C)) x

/-- Injectivity of `GComplex.tensorAssoc`. -/
theorem tensorAssoc_injective (A B C : GComplex k) :
    Function.Injective (GComplex.tensorAssoc A B C).f :=
  (bijective_of_hom_inv (GComplex.tensorAssoc A B C) (GComplex.tensorAssocInv A B C)
    (tensorAssocInv_comp_tensorAssoc A B C) (tensorAssoc_comp_tensorAssocInv A B C)).1

/-- Functoriality of `GComplex.tensorAssocInv` on explicit object triples. -/
theorem tensorAssocInv_map_comp {C D E : DGCat k}
    (p₁ q₁ r₁ : C.Obj) (p₂ q₂ r₂ : D.Obj) (p₃ q₃ r₃ : E.Obj)
    (f : ((C.tensor (D.tensor E)).Hom (p₁, (p₂, p₃)) (q₁, (q₂, q₃))).V)
    (g : ((C.tensor (D.tensor E)).Hom (q₁, (q₂, q₃)) (r₁, (r₂, r₃))).V) :
    (GComplex.tensorAssocInv (C.Hom p₁ r₁) (D.Hom p₂ r₂) (E.Hom p₃ r₃)).f
        (((C.tensor (D.tensor E)).comp (p₁, (p₂, p₃)) (q₁, (q₂, q₃)) (r₁, (r₂, r₃))).f
          (g ⊗ₜ[k] f)) =
      (((C.tensor D).tensor E).comp ((p₁, p₂), p₃) ((q₁, q₂), q₃) ((r₁, r₂), r₃)).f
        ((GComplex.tensorAssocInv (C.Hom q₁ r₁) (D.Hom q₂ r₂) (E.Hom q₃ r₃)).f g ⊗ₜ[k]
          (GComplex.tensorAssocInv (C.Hom p₁ q₁) (D.Hom p₂ q₂) (E.Hom p₃ q₃)).f f) := by
  apply tensorAssoc_injective (C.Hom p₁ r₁) (D.Hom p₂ r₂) (E.Hom p₃ r₃)
  have hcomp := (tensorAssocFunctor C D E).map_comp ((p₁, p₂), p₃) ((q₁, q₂), q₃) ((r₁, r₂), r₃)
    ((GComplex.tensorAssocInv (C.Hom p₁ q₁) (D.Hom p₂ q₂) (E.Hom p₃ q₃)).f f)
    ((GComplex.tensorAssocInv (C.Hom q₁ r₁) (D.Hom q₂ r₂) (E.Hom q₃ r₃)).f g)
  refine (tensorAssoc_apply_inv (C.Hom p₁ r₁) (D.Hom p₂ r₂) (E.Hom p₃ r₃) _).trans ?_
  refine Eq.trans ?_ hcomp.symm
  change ((C.tensor (D.tensor E)).comp (p₁, (p₂, p₃)) (q₁, (q₂, q₃)) (r₁, (r₂, r₃))).f
      (g ⊗ₜ[k] f) =
    ((C.tensor (D.tensor E)).comp (p₁, (p₂, p₃)) (q₁, (q₂, q₃)) (r₁, (r₂, r₃))).f
      ((GComplex.tensorAssoc (C.Hom q₁ r₁) (D.Hom q₂ r₂) (E.Hom q₃ r₃)).f
          ((GComplex.tensorAssocInv (C.Hom q₁ r₁) (D.Hom q₂ r₂) (E.Hom q₃ r₃)).f g) ⊗ₜ[k]
        (GComplex.tensorAssoc (C.Hom p₁ q₁) (D.Hom p₂ q₂) (E.Hom p₃ q₃)).f
          ((GComplex.tensorAssocInv (C.Hom p₁ q₁) (D.Hom p₂ q₂) (E.Hom p₃ q₃)).f f))
  rw [tensorAssoc_apply_inv, tensorAssoc_apply_inv]

/-- Inverse tensor associator dg functor `C ⊗ (D ⊗ E) → (C ⊗ D) ⊗ E`. -/
def tensorAssocFunctorInv (C D E : DGCat k) :
    DGFunctor (C.tensor (D.tensor E)) ((C.tensor D).tensor E) where
  obj p := ((p.1, p.2.1), p.2.2)
  map p q := GComplex.tensorAssocInv (C.Hom p.1 q.1) (D.Hom p.2.1 q.2.1) (E.Hom p.2.2 q.2.2)
  map_id _ := rfl
  map_comp p q r f g := tensorAssocInv_map_comp p.1 q.1 r.1 p.2.1 q.2.1 r.2.1 p.2.2 q.2.2 r.2.2 f g

/-- `tensorAssocFunctorInv` is a strict left inverse to `tensorAssocFunctor`. -/
@[simp] theorem tensorAssocFunctorInv_comp_assoc (C D E : DGCat k) :
    (tensorAssocFunctorInv C D E).compFunctor (tensorAssocFunctor C D E) =
      DGFunctor.id ((C.tensor D).tensor E) := by
  unfold DGFunctor.compFunctor DGFunctor.id tensorAssocFunctorInv tensorAssocFunctor
  congr 1
  exact funext fun p => funext fun q => tensorAssocInv_comp_tensorAssoc _ _ _

/-- `tensorAssocFunctor` is a strict left inverse to `tensorAssocFunctorInv`. -/
@[simp] theorem tensorAssocFunctor_comp_inv (C D E : DGCat k) :
    (tensorAssocFunctor C D E).compFunctor (tensorAssocFunctorInv C D E) =
      DGFunctor.id (C.tensor (D.tensor E)) := by
  unfold DGFunctor.compFunctor DGFunctor.id tensorAssocFunctorInv tensorAssocFunctor
  congr 1
  exact funext fun p => funext fun q => tensorAssoc_comp_tensorAssocInv _ _ _

/-- Naturality of `boxtimesAssocInvLeftHom` on explicit object triples. -/
theorem boxtimesAssocInvLeft_natural {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (p₁ q₁ : C₁.Obj) (p₂ q₂ : C₂.Obj) (p₃ q₃ : C₃.Obj)
    (u : ((C₁.tensor (C₂.tensor C₃)).Hom (p₁, (p₂, p₃)) (q₁, (q₂, q₃))).V)
    (z : ((L₁.boxtimes (L₂.boxtimes L₃)).obj (p₁, (p₂, p₃))).V) :
    (GComplex.tensorAssocInv (L₁.obj q₁) (L₂.obj q₂) (L₃.obj q₃)).f
        (((L₁.boxtimes (L₂.boxtimes L₃)).act (p₁, (p₂, p₃)) (q₁, (q₂, q₃))).f (u ⊗ₜ[k] z)) =
      (((L₁.boxtimes L₂).boxtimes L₃).act ((p₁, p₂), p₃) ((q₁, q₂), q₃)).f
        ((GComplex.tensorAssocInv (C₁.Hom p₁ q₁) (C₂.Hom p₂ q₂) (C₃.Hom p₃ q₃)).f u ⊗ₜ[k]
          (GComplex.tensorAssocInv (L₁.obj p₁) (L₂.obj p₂) (L₃.obj p₃)).f z) := by
  apply tensorAssoc_injective (L₁.obj q₁) (L₂.obj q₂) (L₃.obj q₃)
  have hnat := (boxtimesAssocLeftHom L₁ L₂ L₃).natural ((p₁, p₂), p₃) ((q₁, q₂), q₃)
    ((GComplex.tensorAssocInv (C₁.Hom p₁ q₁) (C₂.Hom p₂ q₂) (C₃.Hom p₃ q₃)).f u)
    ((GComplex.tensorAssocInv (L₁.obj p₁) (L₂.obj p₂) (L₃.obj p₃)).f z)
  refine (tensorAssoc_apply_inv (L₁.obj q₁) (L₂.obj q₂) (L₃.obj q₃) _).trans ?_
  refine Eq.trans ?_ hnat.symm
  change ((L₁.boxtimes (L₂.boxtimes L₃)).act (p₁, (p₂, p₃)) (q₁, (q₂, q₃))).f (u ⊗ₜ[k] z) =
    ((L₁.boxtimes (L₂.boxtimes L₃)).act (p₁, (p₂, p₃)) (q₁, (q₂, q₃))).f
      ((GComplex.tensorAssoc (C₁.Hom p₁ q₁) (C₂.Hom p₂ q₂) (C₃.Hom p₃ q₃)).f
          ((GComplex.tensorAssocInv (C₁.Hom p₁ q₁) (C₂.Hom p₂ q₂) (C₃.Hom p₃ q₃)).f u) ⊗ₜ[k]
        (GComplex.tensorAssoc (L₁.obj p₁) (L₂.obj p₂) (L₃.obj p₃)).f
          ((GComplex.tensorAssocInv (L₁.obj p₁) (L₂.obj p₂) (L₃.obj p₃)).f z))
  rw [tensorAssoc_apply_inv, tensorAssoc_apply_inv]

/-- Inverse associator on external products of three left modules. -/
def boxtimesAssocInvLeftHom {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule) :
    (L₁.boxtimes (L₂.boxtimes L₃)).Hom
      ((tensorAssocFunctorInv C₁ C₂ C₃).restrictLeft ((L₁.boxtimes L₂).boxtimes L₃)) where
  app p := GComplex.tensorAssocInv (L₁.obj p.1) (L₂.obj p.2.1) (L₃.obj p.2.2)
  natural p q u z :=
    boxtimesAssocInvLeft_natural L₁ L₂ L₃ p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2 u z

/-- Total-differential associator pushforward on `barTailTotal`. -/
def pushTailAssocTotal {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj) :
    GComplex.Hom (barTailTotal ((L₁.boxtimes L₂).boxtimes L₃) ((a, b), c))
      (barTailTotal (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c))) :=
  pushTailTotal (tensorAssocFunctor C₁ C₂ C₃) (boxtimesAssocLeftHom L₁ L₂ L₃) ((a, b), c)

/-- Inverse total-differential associator pushforward on `barTailTotal`. -/
def pushTailAssocInvTotal {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj) :
    GComplex.Hom (barTailTotal (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c)))
      (barTailTotal ((L₁.boxtimes L₂).boxtimes L₃) ((a, b), c)) :=
  pushTailTotal (tensorAssocFunctorInv C₁ C₂ C₃) (boxtimesAssocInvLeftHom L₁ L₂ L₃) (a, (b, c))

/-- Helper: if a dg endofunctor equals `DGFunctor.id` and its module map equals `id`, then
`pushTailTotal` is heterogeneously equal to the identity map on elements. -/
private theorem pushTailTotal_id_of_app {E : DGCat k} (L : E.LeftModule)
    {F : DGFunctor E E} (hF : F = DGFunctor.id E)
    (φ : L.Hom (F.restrictLeft L))
    (hφ : ∀ a, HEq (φ.app a) (GComplex.Hom.id (L.obj a))) (a : E.Obj) (z : (barTailTotal L a).V) :
    HEq ((pushTailTotal F φ a).f z) z := by
  subst F
  have hL : φ = DGFunctor.idLeftHom L := by
    cases φ
    unfold DGFunctor.idLeftHom
    congr 1
    exact funext fun x => eq_of_heq (hφ x)
  rw [hL, pushTailTotal_id]
  rfl

/-- `pushTailAssocInvTotal` is a strict left inverse to `pushTailAssocTotal`. -/
@[simp] theorem pushTailAssocTotal_cancel_left {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj) :
    (pushTailAssocInvTotal L₁ L₂ L₃ a b c).comp (pushTailAssocTotal L₁ L₂ L₃ a b c) =
      GComplex.Hom.id (barTailTotal ((L₁.boxtimes L₂).boxtimes L₃) ((a, b), c)) := by
  refine (pushTailTotal_comp (tensorAssocFunctor C₁ C₂ C₃) (tensorAssocFunctorInv C₁ C₂ C₃)
    (boxtimesAssocLeftHom L₁ L₂ L₃) (boxtimesAssocInvLeftHom L₁ L₂ L₃) ((a, b), c)).trans ?_
  refine GComplex.Hom.ext (LinearMap.ext fun z => eq_of_heq ?_)
  exact pushTailTotal_id_of_app ((L₁.boxtimes L₂).boxtimes L₃)
    (tensorAssocFunctorInv_comp_assoc C₁ C₂ C₃) _
    (fun p => heq_of_eq (tensorAssocInv_comp_tensorAssoc (L₁.obj p.1.1) (L₂.obj p.1.2)
      (L₃.obj p.2))) ((a, b), c) z

/-- `pushTailAssocTotal` is a strict left inverse to `pushTailAssocInvTotal`. -/
@[simp] theorem pushTailAssocTotal_cancel_right {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj) :
    (pushTailAssocTotal L₁ L₂ L₃ a b c).comp (pushTailAssocInvTotal L₁ L₂ L₃ a b c) =
      GComplex.Hom.id (barTailTotal (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c))) := by
  refine (pushTailTotal_comp (tensorAssocFunctorInv C₁ C₂ C₃) (tensorAssocFunctor C₁ C₂ C₃)
    (boxtimesAssocInvLeftHom L₁ L₂ L₃) (boxtimesAssocLeftHom L₁ L₂ L₃) (a, (b, c))).trans ?_
  refine GComplex.Hom.ext (LinearMap.ext fun z => eq_of_heq ?_)
  exact pushTailTotal_id_of_app (L₁.boxtimes (L₂.boxtimes L₃))
    (tensorAssocFunctor_comp_inv C₁ C₂ C₃) _
    (fun p => heq_of_eq (tensorAssoc_comp_tensorAssocInv (L₁.obj p.1) (L₂.obj p.2.1)
      (L₃.obj p.2.2))) (a, (b, c)) z

/-- `pushTailAssocTotal` is a bigraded chain isomorphism (hence a quasi-isomorphism). -/
theorem pushTailAssocTotal_quasiIso {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj) :
    (pushTailAssocTotal L₁ L₂ L₃ a b c).QuasiIso :=
  (pushTailAssocTotal L₁ L₂ L₃ a b c).quasiIso_of_bijective
    (bijective_of_hom_inv _ _
      (pushTailAssocTotal_cancel_left L₁ L₂ L₃ a b c)
      (pushTailAssocTotal_cancel_right L₁ L₂ L₃ a b c))

/-- Total-differential Koszul braiding pushforward on `barTailTotal`. -/
def pushTailBraidTotal {C D : DGCat k} (L : C.LeftModule) (K : D.LeftModule)
    (a : C.Obj) (b : D.Obj) :
    GComplex.Hom (barTailTotal (L.boxtimes K) (a, b)) (barTailTotal (K.boxtimes L) (b, a)) :=
  pushTailTotal (braid C D) (L.boxtimesBraid K) (a, b)

/-- Braiding a bar tail twice is strictly the identity on `barTailTotal`. -/
@[simp] theorem pushTailBraidTotal_cancel {C D : DGCat k} (L : C.LeftModule) (K : D.LeftModule)
    (a : C.Obj) (b : D.Obj) :
    (pushTailBraidTotal K L b a).comp (pushTailBraidTotal L K a b) =
      GComplex.Hom.id (barTailTotal (L.boxtimes K) (a, b)) := by
  refine (pushTailTotal_comp (braid C D) (braid D C)
    (L.boxtimesBraid K) (K.boxtimesBraid L) (a, b)).trans ?_
  refine GComplex.Hom.ext (LinearMap.ext fun z => eq_of_heq ?_)
  exact pushTailTotal_id_of_app (L.boxtimes K) (braid_cancel C D) _
    (fun p => heq_of_eq (GComplex.koszulHom_cancel (L.obj p.1) (K.obj p.2))) (a, b) z

/-- `pushTailBraidTotal` is a bigraded chain isomorphism (hence a quasi-isomorphism). -/
theorem pushTailBraidTotal_quasiIso {C D : DGCat k} (L : C.LeftModule) (K : D.LeftModule)
    (a : C.Obj) (b : D.Obj) :
    (pushTailBraidTotal L K a b).QuasiIso :=
  (pushTailBraidTotal L K a b).quasiIso_of_bijective
    (bijective_of_hom_inv _ _
      (pushTailBraidTotal_cancel L K a b) (pushTailBraidTotal_cancel K L b a))

/-! ### 3b. Symmetric monoidal chain-map coherence laws for `ezTotalHom` -/

/-- Strict naturality of `ezTotalHom` as an equality of chain maps on `barTailTotal`. -/
theorem ezTotalHom_natural {C D C' D' : DGCat k} (F : DGFunctor C C') (G : DGFunctor D D')
    {L : C.LeftModule} {K : D.LeftModule} {L' : C'.LeftModule} {K' : D'.LeftModule}
    (φ : L.Hom (F.restrictLeft L')) (ψ : K.Hom (G.restrictLeft K')) (a : C.Obj) (b : D.Obj) :
    (pushTailTotal (F.tensor G) (φ.boxtimes F G ψ) (a, b)).comp (ezTotalHom L K a b) =
      (ezTotalHom L' K' (F.obj a) (G.obj b)).comp
        ((pushTailTotal F φ a).tensorMap (pushTailTotal G ψ b)) :=
  GComplex.Hom.ext <| TensorProduct.ext' fun u v => pushTail_ezTotal F G φ ψ a b u v

/-- Strict associativity of `ezTotalHom` as an equality of chain maps on `barTailTotal`. -/
theorem ezTotalHom_assoc {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj) :
    (pushTailAssocTotal L₁ L₂ L₃ a b c).comp
        ((ezTotalHom (L₁.boxtimes L₂) L₃ (a, b) c).comp
          ((ezTotalHom L₁ L₂ a b).tensorMap (GComplex.Hom.id (barTailTotal L₃ c)))) =
      (ezTotalHom L₁ (L₂.boxtimes L₃) a (b, c)).comp
        (((GComplex.Hom.id (barTailTotal L₁ a)).tensorMap (ezTotalHom L₂ L₃ b c)).comp
          (GComplex.tensorAssoc (barTailTotal L₁ a) (barTailTotal L₂ b) (barTailTotal L₃ c))) := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun xy z₃ => ?_)
  let U := barTailTotal L₁ a
  let V := barTailTotal L₂ b
  let W := barTailTotal L₃ c
  let l := ((pushTailAssocTotal L₁ L₂ L₃ a b c).comp
      ((ezTotalHom (L₁.boxtimes L₂) L₃ (a, b) c).comp
        ((ezTotalHom L₁ L₂ a b).tensorMap (GComplex.Hom.id W)))).f ∘ₗ
    (TensorProduct.mk k (U.tensor V).V W.V).flip z₃
  let r := ((ezTotalHom L₁ (L₂.boxtimes L₃) a (b, c)).comp
      (((GComplex.Hom.id U).tensorMap (ezTotalHom L₂ L₃ b c)).comp
        (GComplex.tensorAssoc U V W))).f ∘ₗ
    (TensorProduct.mk k (U.tensor V).V W.V).flip z₃
  suffices h : l = r from LinearMap.congr_fun h xy
  refine TensorProduct.ext' fun z₁ z₂ => ?_
  exact ezTotal_assoc L₁ L₂ L₃ a b c z₁ z₂ z₃

/-- Strict Koszul braiding of `ezTotalHom` as an equality of chain maps on `barTailTotal`. -/
theorem ezTotalHom_braid {C D : DGCat k} (L : C.LeftModule) (K : D.LeftModule)
    (a : C.Obj) (b : D.Obj) :
    (pushTailBraidTotal L K a b).comp (ezTotalHom L K a b) =
      (ezTotalHom K L b a).comp (GComplex.koszulHom (barTailTotal L a) (barTailTotal K b)) := by
  refine GComplex.Hom.ext (GComplex.tensor_hom_ext (barTailTotal L a) (barTailTotal K b)
    fun hu qu hv qv u v hu_mem hv_mem => ?_)
  change ((braid C D).pushTail (L.boxtimesBraid K) (a, b)).f (ezTotal L K a b u v) =
    (ezTotalHom K L b a).f (GComplex.koszul (barTailTotal L a) (barTailTotal K b) (u ⊗ₜ[k] v))
  rw [GComplex.koszul_tmul (barTailTotal L a) (barTailTotal K b) hu_mem hv_mem, map_zsmul]
  exact pushTail_ez_braid L K a b hu_mem hv_mem

/-- Chain map `barTailTotal L₂ b → (barTailTotal L₁ a) ⊗ (barTailTotal L₂ b)` inserting a closed
degree-`(0, 0)` length-zero tail `x ∈ L₁(a)` on the left. -/
def tailInsertLeftHom {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) (x : (L₁.obj a).V)
    (hx_deg : x ∈ (L₁.obj a).deg 0 0) (hx_d : (L₁.obj a).d x = 0) :
    GComplex.Hom (barTailTotal L₂ b) ((barTailTotal L₁ a).tensor (barTailTotal L₂ b)) where
  f := TensorProduct.mk k (barTailTotal L₁ a).V (barTailTotal L₂ b).V (barTailIncl L₁ a 0 x)
  comm := LinearMap.ext fun z => by
    have hx_tot : (barTailTotal L₁ a).d (barTailIncl L₁ a 0 x) = 0 := by
      change (barTailInternal L₁ a).d (barTailIncl L₁ a 0 x) +
        barTailFace L₁ a (barTailIncl L₁ a 0 x) = 0
      rw [GComplex.sum_d_incl]
      change barTailIncl L₁ a 0 ((L₁.obj a).d x) + barTailFace L₁ a (barTailIncl L₁ a 0 x) = 0
      rw [hx_d, map_zero, barTailFace_incl_zero, add_zero]
    have hx_sgn : (barTailTotal L₁ a).sgn (barTailIncl L₁ a 0 x) = barTailIncl L₁ a 0 x := by
      have hm := GComplex.sumIncl_mem (fun n => barT L₁ n a) 0 hx_deg
      rw [(barTailTotal L₁ a).sgn_deg 0 0 _ hm, Int.negOnePow_zero, Units.val_one, one_smul]
    change barTailIncl L₁ a 0 x ⊗ₜ[k] (barTailTotal L₂ b).d z =
      ((barTailTotal L₁ a).tensor (barTailTotal L₂ b)).d (barTailIncl L₁ a 0 x ⊗ₜ[k] z)
    rw [GComplex.tensor_d_tmul, hx_tot, zero_tmul, zero_add, hx_sgn]
  deg_le h q z hz := GComplex.tmul_mem_tensorDeg (barTailTotal L₁ a) (barTailTotal L₂ b)
    (GComplex.sumIncl_mem (fun n => barT L₁ n a) 0 hx_deg) hz (zero_add h) (zero_add q)

/-- Chain map `barTailTotal L₁ a → (barTailTotal L₁ a) ⊗ (barTailTotal L₂ b)` inserting a closed
degree-`(0, 0)` length-zero tail `y ∈ L₂(b)` on the right. -/
def tailInsertRightHom {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) (y : (L₂.obj b).V)
    (hy_deg : y ∈ (L₂.obj b).deg 0 0) (hy_d : (L₂.obj b).d y = 0) :
    GComplex.Hom (barTailTotal L₁ a) ((barTailTotal L₁ a).tensor (barTailTotal L₂ b)) where
  f := (TensorProduct.mk k (barTailTotal L₁ a).V (barTailTotal L₂ b).V).flip
    (barTailIncl L₂ b 0 y)
  comm := LinearMap.ext fun z => by
    have hy_tot : (barTailTotal L₂ b).d (barTailIncl L₂ b 0 y) = 0 := by
      change (barTailInternal L₂ b).d (barTailIncl L₂ b 0 y) +
        barTailFace L₂ b (barTailIncl L₂ b 0 y) = 0
      rw [GComplex.sum_d_incl]
      change barTailIncl L₂ b 0 ((L₂.obj b).d y) + barTailFace L₂ b (barTailIncl L₂ b 0 y) = 0
      rw [hy_d, map_zero, barTailFace_incl_zero, add_zero]
    change (barTailTotal L₁ a).d z ⊗ₜ[k] barTailIncl L₂ b 0 y =
      ((barTailTotal L₁ a).tensor (barTailTotal L₂ b)).d (z ⊗ₜ[k] barTailIncl L₂ b 0 y)
    rw [GComplex.tensor_d_tmul, hy_tot, tmul_zero, add_zero]
  deg_le h q z hz := GComplex.tmul_mem_tensorDeg (barTailTotal L₁ a) (barTailTotal L₂ b)
    hz (GComplex.sumIncl_mem (fun n => barT L₂ n b) 0 hy_deg) (add_zero h) (add_zero q)

/-- Strict left unit law for `ezTotalHom` on `barTailTotal`: shuffling with a closed
degree-`(0, 0)` length-zero tail on the left equals `pushTailTotal` along `inlFunctor`. -/
theorem ezTotalHom_unitLeft {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) (x : (L₁.obj a).V)
    (hx_deg : x ∈ (L₁.obj a).deg 0 0) (hx_d : (L₁.obj a).d x = 0) :
    (ezTotalHom L₁ L₂ a b).comp (tailInsertLeftHom L₁ L₂ a b x hx_deg hx_d) =
      pushTailTotal (inlFunctor C D a) (inlBoxtimesLeftHom L₁ L₂ a x hx_deg hx_d) b := by
  refine GComplex.Hom.ext (GComplex.sum_ext (A := fun s => barT L₂ s b) fun s t₂ => ?_)
  change ezTotal L₁ L₂ a b (barTailIncl L₁ a 0 x) (barTailIncl L₂ b s t₂) =
    ((inlFunctor C D a).pushTail (inlBoxtimesLeftHom L₁ L₂ a x hx_deg hx_d) b).f
      (barTailIncl L₂ b s t₂)
  rw [ezTotal_incl, DGFunctor.pushTail_incl]
  exact ezInternal_zero_left L₁ L₂ a x hx_deg hx_d s b t₂

/-- Strict right unit law for `ezTotalHom` on `barTailTotal`: shuffling with a closed
degree-`(0, 0)` length-zero tail on the right equals `pushTailTotal` along `inrFunctor`. -/
theorem ezTotalHom_unitRight {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (a : C.Obj) (b : D.Obj) (y : (L₂.obj b).V)
    (hy_deg : y ∈ (L₂.obj b).deg 0 0) (hy_d : (L₂.obj b).d y = 0) :
    (ezTotalHom L₁ L₂ a b).comp (tailInsertRightHom L₁ L₂ a b y hy_deg hy_d) =
      pushTailTotal (inrFunctor C D b) (inrBoxtimesLeftHom L₁ L₂ b y hy_deg hy_d) a := by
  refine GComplex.Hom.ext (GComplex.sum_ext (A := fun r => barT L₁ r a) fun r t₁ => ?_)
  change ezTotal L₁ L₂ a b (barTailIncl L₁ a r t₁) (barTailIncl L₂ b 0 y) =
    ((inrFunctor C D b).pushTail (inrBoxtimesLeftHom L₁ L₂ b y hy_deg hy_d) a).f
      (barTailIncl L₁ a r t₁)
  rw [ezTotal_incl, DGFunctor.pushTail_incl]
  exact ezInternal_zero_right L₁ L₂ b y hy_deg hy_d r a t₁

/-- Cohomological symmetry of `ezTotalHom`: braiding on the target equals precomposing with
`koszulHom` on cohomology. -/
theorem ezTotalHom_mapH_braid {C D : DGCat k} (L : C.LeftModule) (K : D.LeftModule)
    (a : C.Obj) (b : D.Obj) (ξ : ((barTailTotal L a).tensor (barTailTotal K b)).H) :
    (pushTailBraidTotal L K a b).mapH ((ezTotalHom L K a b).mapH ξ) =
      (ezTotalHom K L b a).mapH ((GComplex.koszulHom (barTailTotal L a) (barTailTotal K b)).mapH ξ)
    := by
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp, ezTotalHom_braid]

/-- Cohomological associativity of `ezTotalHom`. -/
theorem ezTotalHom_mapH_assoc {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj)
    (ξ : (((barTailTotal L₁ a).tensor (barTailTotal L₂ b)).tensor (barTailTotal L₃ c)).H) :
    (pushTailAssocTotal L₁ L₂ L₃ a b c).mapH
        ((ezTotalHom (L₁.boxtimes L₂) L₃ (a, b) c).mapH
          (((ezTotalHom L₁ L₂ a b).tensorMap (GComplex.Hom.id (barTailTotal L₃ c))).mapH ξ)) =
      (ezTotalHom L₁ (L₂.boxtimes L₃) a (b, c)).mapH
        ((((GComplex.Hom.id (barTailTotal L₁ a)).tensorMap (ezTotalHom L₂ L₃ b c)).mapH
          ((GComplex.tensorAssoc (barTailTotal L₁ a) (barTailTotal L₂ b)
            (barTailTotal L₃ c)).mapH ξ))) := by
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp,
    ← GComplex.Hom.mapH_comp, hom_comp_assoc, hom_comp_assoc, ezTotalHom_assoc]

/-- Bundled symmetric monoidal Eilenberg–Zilber bar-tail shuffle package unifying
`BarShuffleCore`, `BarShuffle`, `BarShuffleAssoc`, `BarShuffleUnit`, `BarShuffleNaturality`,
and `BarShuffleSymmetry`. -/
structure BarTailShuffleMonoidalPackage {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj) where
  /-- Binary Eilenberg–Zilber shuffle chain map on `(L₁, L₂)`. -/
  shuffle₁₂ : GComplex.Hom ((barTailTotal L₁ a).tensor (barTailTotal L₂ b))
    (barTailTotal (L₁.boxtimes L₂) (a, b))
  /-- Three-part decomposition `ezZeroPart + ezLeftPart + ezRightPart`. -/
  three_part : ezTotal L₁ L₂ a b =
    ezZeroPart L₁ L₂ a b + ezLeftPart L₁ L₂ a b + ezRightPart L₁ L₂ a b
  /-- Bar-face Leibniz rule on `ezTotal`. -/
  face_leibniz : ∀ z₁ z₂,
    barTailFace (L₁.boxtimes L₂) (a, b) (ezTotal L₁ L₂ a b z₁ z₂) =
      ezTotal L₁ L₂ a b (barTailFace L₁ a z₁) z₂ +
        ezTotal L₁ L₂ a b ((barTailInternal L₁ a).sgn z₁) (barTailFace L₂ b z₂)
  /-- Strict associativity chain-map identity for `(L₁, L₂, L₃)`. -/
  assoc :
    (pushTailAssocTotal L₁ L₂ L₃ a b c).comp
        ((ezTotalHom (L₁.boxtimes L₂) L₃ (a, b) c).comp
          (shuffle₁₂.tensorMap (GComplex.Hom.id (barTailTotal L₃ c)))) =
      (ezTotalHom L₁ (L₂.boxtimes L₃) a (b, c)).comp
        (((GComplex.Hom.id (barTailTotal L₁ a)).tensorMap (ezTotalHom L₂ L₃ b c)).comp
          (GComplex.tensorAssoc (barTailTotal L₁ a) (barTailTotal L₂ b) (barTailTotal L₃ c)))
  /-- Strict Koszul braiding chain-map identity for `(L₁, L₂)`. -/
  braid_law :
    (pushTailBraidTotal L₁ L₂ a b).comp shuffle₁₂ =
      (ezTotalHom L₂ L₁ b a).comp (GComplex.koszulHom (barTailTotal L₁ a) (barTailTotal L₂ b))
  /-- Involution of `pushTailBraidTotal`. -/
  braid_cancel :
    (pushTailBraidTotal L₂ L₁ b a).comp (pushTailBraidTotal L₁ L₂ a b) =
      GComplex.Hom.id (barTailTotal (L₁.boxtimes L₂) (a, b))
  /-- Associator pushforward cohomology equivalence. -/
  assocHEquiv :
    (barTailTotal ((L₁.boxtimes L₂).boxtimes L₃) ((a, b), c)).H ≃ₗ[k]
      (barTailTotal (L₁.boxtimes (L₂.boxtimes L₃)) (a, (b, c))).H
  /-- Braiding pushforward cohomology equivalence. -/
  braidHEquiv :
    (barTailTotal (L₁.boxtimes L₂) (a, b)).H ≃ₗ[k]
      (barTailTotal (L₂.boxtimes L₁) (b, a)).H

namespace BarTailShuffleMonoidalPackage

/-- Canonical symmetric monoidal bar-tail shuffle package for `(L₁, L₂, L₃)` at `(a, b, c)`. -/
def ofLeftModules {C₁ C₂ C₃ : DGCat k}
    (L₁ : C₁.LeftModule) (L₂ : C₂.LeftModule) (L₃ : C₃.LeftModule)
    (a : C₁.Obj) (b : C₂.Obj) (c : C₃.Obj) :
    BarTailShuffleMonoidalPackage L₁ L₂ L₃ a b c where
  shuffle₁₂ := ezTotalHom L₁ L₂ a b
  three_part := ezTotal_eq_parts L₁ L₂ a b
  face_leibniz := ezTotal_face L₁ L₂ a b
  assoc := ezTotalHom_assoc L₁ L₂ L₃ a b c
  braid_law := ezTotalHom_braid L₁ L₂ a b
  braid_cancel := pushTailBraidTotal_cancel L₁ L₂ a b
  assocHEquiv := hEquivOfQuasiIso (pushTailAssocTotal L₁ L₂ L₃ a b c)
    (pushTailAssocTotal_quasiIso L₁ L₂ L₃ a b c)
  braidHEquiv := hEquivOfQuasiIso (pushTailBraidTotal L₁ L₂ a b)
    (pushTailBraidTotal_quasiIso L₁ L₂ a b)

end BarTailShuffleMonoidalPackage

end BarTailShuffleMonoidal

/-! ## 4. Two-Sided Bar Tensor Shuffle Symmetric Monoidal Package & Bimodule Interchange -/

section BarTensorShuffleMonoidal

variable {k : Type} [CommRing k]

/-! ### 4a. Chain-map symmetric monoidal coherence for `barTensorShuffle` -/

/-- Naturality of `boxtimesAssocInvRightHom` on explicit object triples. -/
theorem boxtimesAssocInvRight_natural {C₁ C₂ C₃ : DGCat k}
    (M₁ : C₁.RightModule) (M₂ : C₂.RightModule) (M₃ : C₃.RightModule)
    (p₁ q₁ : C₁.Obj) (p₂ q₂ : C₂.Obj) (p₃ q₃ : C₃.Obj)
    (f : ((C₁.tensor (C₂.tensor C₃)).Hom (p₁, (p₂, p₃)) (q₁, (q₂, q₃))).V)
    (m : ((M₁.boxtimes (M₂.boxtimes M₃)).obj (q₁, (q₂, q₃))).V) :
    (GComplex.tensorAssocInv (M₁.obj p₁) (M₂.obj p₂) (M₃.obj p₃)).f
        (((M₁.boxtimes (M₂.boxtimes M₃)).act (p₁, (p₂, p₃)) (q₁, (q₂, q₃))).f (m ⊗ₜ[k] f)) =
      (((M₁.boxtimes M₂).boxtimes M₃).act ((p₁, p₂), p₃) ((q₁, q₂), q₃)).f
        ((GComplex.tensorAssocInv (M₁.obj q₁) (M₂.obj q₂) (M₃.obj q₃)).f m ⊗ₜ[k]
          (GComplex.tensorAssocInv (C₁.Hom p₁ q₁) (C₂.Hom p₂ q₂) (C₃.Hom p₃ q₃)).f f) := by
  apply tensorAssoc_injective (M₁.obj p₁) (M₂.obj p₂) (M₃.obj p₃)
  have hnat := (boxtimesAssocRightHom M₁ M₂ M₃).natural ((p₁, p₂), p₃) ((q₁, q₂), q₃)
    ((GComplex.tensorAssocInv (C₁.Hom p₁ q₁) (C₂.Hom p₂ q₂) (C₃.Hom p₃ q₃)).f f)
    ((GComplex.tensorAssocInv (M₁.obj q₁) (M₂.obj q₂) (M₃.obj q₃)).f m)
  refine (tensorAssoc_apply_inv (M₁.obj p₁) (M₂.obj p₂) (M₃.obj p₃) _).trans ?_
  refine Eq.trans ?_ hnat.symm
  change ((M₁.boxtimes (M₂.boxtimes M₃)).act (p₁, (p₂, p₃)) (q₁, (q₂, q₃))).f (m ⊗ₜ[k] f) =
    ((M₁.boxtimes (M₂.boxtimes M₃)).act (p₁, (p₂, p₃)) (q₁, (q₂, q₃))).f
      ((GComplex.tensorAssoc (M₁.obj q₁) (M₂.obj q₂) (M₃.obj q₃)).f
          ((GComplex.tensorAssocInv (M₁.obj q₁) (M₂.obj q₂) (M₃.obj q₃)).f m) ⊗ₜ[k]
        (GComplex.tensorAssoc (C₁.Hom p₁ q₁) (C₂.Hom p₂ q₂) (C₃.Hom p₃ q₃)).f
          ((GComplex.tensorAssocInv (C₁.Hom p₁ q₁) (C₂.Hom p₂ q₂) (C₃.Hom p₃ q₃)).f f))
  rw [tensorAssoc_apply_inv, tensorAssoc_apply_inv]

/-- Inverse associator on external products of three right modules. -/
def boxtimesAssocInvRightHom {C₁ C₂ C₃ : DGCat k}
    (M₁ : C₁.RightModule) (M₂ : C₂.RightModule) (M₃ : C₃.RightModule) :
    (M₁.boxtimes (M₂.boxtimes M₃)).Hom
      ((tensorAssocFunctorInv C₁ C₂ C₃).restrictRight ((M₁.boxtimes M₂).boxtimes M₃)) where
  app p := GComplex.tensorAssocInv (M₁.obj p.1) (M₂.obj p.2.1) (M₃.obj p.2.2)
  natural p q f m :=
    boxtimesAssocInvRight_natural M₁ M₂ M₃ p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2 f m

/-- Inverse two-sided bar tensor associator pushforward. -/
def barTensorAssocInv {C D E : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (P : E.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (J : E.LeftModule) :
    GComplex.Hom (barTensor (M.boxtimes (N.boxtimes P)) (L.boxtimes (K.boxtimes J)))
      (barTensor ((M.boxtimes N).boxtimes P) ((L.boxtimes K).boxtimes J)) :=
  (tensorAssocFunctorInv C D E).pushBarTensor
    (boxtimesAssocInvRightHom M N P) (boxtimesAssocInvLeftHom L K J)

private theorem pushBarTensor_id_of_app' {E : DGCat k} (M : E.RightModule) (L : E.LeftModule)
    {F : DGFunctor E E} (hF : F = DGFunctor.id E)
    (φ : M.Hom (F.restrictRight M)) (ψ : L.Hom (F.restrictLeft L))
    (hφ : ∀ a, HEq (φ.app a) (GComplex.Hom.id (M.obj a)))
    (hψ : ∀ a, HEq (ψ.app a) (GComplex.Hom.id (L.obj a)))
    (z : (barTensor M L).V) : (F.pushBarTensor φ ψ).f z = z := by
  subst F
  have hR : φ = DGFunctor.idRightHom M := by
    cases φ; unfold DGFunctor.idRightHom; congr 1; exact funext fun a => eq_of_heq (hφ a)
  have hL : ψ = DGFunctor.idLeftHom L := by
    cases ψ; unfold DGFunctor.idLeftHom; congr 1; exact funext fun a => eq_of_heq (hψ a)
  rw [hR, hL]
  exact DGFunctor.pushBarTensor_id M L z

/-- `barTensorAssocInv` is a strict left inverse to `barTensorAssoc`. -/
@[simp] theorem barTensorAssoc_cancel_left {C D E : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (P : E.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (J : E.LeftModule) :
    (barTensorAssocInv M N P L K J).comp (barTensorAssoc M N P L K J) =
      GComplex.Hom.id (barTensor ((M.boxtimes N).boxtimes P) ((L.boxtimes K).boxtimes J)) := by
  refine GComplex.Hom.ext (LinearMap.ext fun z => ?_)
  refine (DGFunctor.pushBarTensor_comp (tensorAssocFunctor C D E) (tensorAssocFunctorInv C D E)
    (boxtimesAssocRightHom M N P) (boxtimesAssocInvRightHom M N P)
    (boxtimesAssocLeftHom L K J) (boxtimesAssocInvLeftHom L K J) z).trans ?_
  exact pushBarTensor_id_of_app' ((M.boxtimes N).boxtimes P) ((L.boxtimes K).boxtimes J)
    (tensorAssocFunctorInv_comp_assoc C D E) _ _
    (fun a => heq_of_eq (tensorAssocInv_comp_tensorAssoc (M.obj a.1.1) (N.obj a.1.2) (P.obj a.2)))
    (fun a => heq_of_eq (tensorAssocInv_comp_tensorAssoc (L.obj a.1.1) (K.obj a.1.2) (J.obj a.2)))
    z

/-- `barTensorAssoc` is a strict left inverse to `barTensorAssocInv`. -/
@[simp] theorem barTensorAssoc_cancel_right {C D E : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (P : E.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (J : E.LeftModule) :
    (barTensorAssoc M N P L K J).comp (barTensorAssocInv M N P L K J) =
      GComplex.Hom.id (barTensor (M.boxtimes (N.boxtimes P)) (L.boxtimes (K.boxtimes J))) := by
  refine GComplex.Hom.ext (LinearMap.ext fun z => ?_)
  refine (DGFunctor.pushBarTensor_comp (tensorAssocFunctorInv C D E) (tensorAssocFunctor C D E)
    (boxtimesAssocInvRightHom M N P) (boxtimesAssocRightHom M N P)
    (boxtimesAssocInvLeftHom L K J) (boxtimesAssocLeftHom L K J) z).trans ?_
  exact pushBarTensor_id_of_app' (M.boxtimes (N.boxtimes P)) (L.boxtimes (K.boxtimes J))
    (tensorAssocFunctor_comp_inv C D E) _ _
    (fun a => heq_of_eq (tensorAssoc_comp_tensorAssocInv (M.obj a.1) (N.obj a.2.1) (P.obj a.2.2)))
    (fun a => heq_of_eq (tensorAssoc_comp_tensorAssocInv (L.obj a.1) (K.obj a.2.1) (J.obj a.2.2)))
    z

/-- `barTensorAssoc` is a bigraded chain isomorphism (hence a quasi-isomorphism). -/
theorem barTensorAssoc_quasiIso {C D E : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (P : E.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (J : E.LeftModule) :
    (barTensorAssoc M N P L K J).QuasiIso :=
  (barTensorAssoc M N P L K J).quasiIso_of_bijective
    (bijective_of_hom_inv _ _
      (barTensorAssoc_cancel_left M N P L K J) (barTensorAssoc_cancel_right M N P L K J))

/-- `barTensorSwap` is a bigraded chain isomorphism (hence a quasi-isomorphism). -/
theorem barTensorSwap_quasiIso {C D : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (L : C.LeftModule) (K : D.LeftModule) :
    (barTensorSwap M N L K).QuasiIso :=
  (barTensorSwap M N L K).quasiIso_of_bijective
    (bijective_of_hom_inv _ _
      (barTensorSwap_cancel M N L K) (barTensorSwap_cancel N M K L))

/-- Strict naturality of `barTensorShuffle` as an equality of `GComplex.Hom` chain maps. -/
theorem barTensorShuffle_natural_hom {C D C' D' : DGCat k}
    (F : DGFunctor C C') (G : DGFunctor D D')
    {M : C.RightModule} {N : D.RightModule} {M' : C'.RightModule} {N' : D'.RightModule}
    {L : C.LeftModule} {K : D.LeftModule} {L' : C'.LeftModule} {K' : D'.LeftModule}
    (φM : M.Hom (F.restrictRight M')) (ψN : N.Hom (G.restrictRight N'))
    (φL : L.Hom (F.restrictLeft L')) (ψK : K.Hom (G.restrictLeft K')) :
    ((F.tensor G).pushBarTensor (φM.boxtimes F G ψN) (φL.boxtimes F G ψK)).comp
        (barTensorShuffle M N L K) =
      (barTensorShuffle M' N' L' K').comp
        ((F.pushBarTensor φM φL).tensorMap (G.pushBarTensor ψN ψK)) :=
  GComplex.Hom.ext <| TensorProduct.ext' fun x y =>
    barTensorShuffle_natural F G φM ψN φL ψK x y

/-- Strict associativity of `barTensorShuffle` as an equality of `GComplex.Hom` chain maps. -/
theorem barTensorShuffle_assoc_hom {C D E : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (P : E.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (J : E.LeftModule) :
    (barTensorAssoc M N P L K J).comp
        ((barTensorShuffle (M.boxtimes N) P (L.boxtimes K) J).comp
          ((barTensorShuffle M N L K).tensorMap (GComplex.Hom.id (barTensor P J)))) =
      (barTensorShuffle M (N.boxtimes P) L (K.boxtimes J)).comp
        (((GComplex.Hom.id (barTensor M L)).tensorMap (barTensorShuffle N P K J)).comp
          (GComplex.tensorAssoc (barTensor M L) (barTensor N K) (barTensor P J))) := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun xy w => ?_)
  let U := barTensor M L
  let V := barTensor N K
  let W := barTensor P J
  let l := ((barTensorAssoc M N P L K J).comp
      ((barTensorShuffle (M.boxtimes N) P (L.boxtimes K) J).comp
        ((barTensorShuffle M N L K).tensorMap (GComplex.Hom.id W)))).f ∘ₗ
    (TensorProduct.mk k (U.tensor V).V W.V).flip w
  let r := ((barTensorShuffle M (N.boxtimes P) L (K.boxtimes J)).comp
      (((GComplex.Hom.id U).tensorMap (barTensorShuffle N P K J)).comp
        (GComplex.tensorAssoc U V W))).f ∘ₗ
    (TensorProduct.mk k (U.tensor V).V W.V).flip w
  suffices h : l = r from LinearMap.congr_fun h xy
  refine TensorProduct.ext' fun u v => ?_
  exact barTensorShuffle_assoc M N P L K J u v w

/-- Chain map inserting a closed degree-`(0, 0)` length-zero pair on the left of a two-sided
bar tensor. -/
def barPairInsertLeftHom {C D : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (L : C.LeftModule) (K : D.LeftModule)
    (a : C.Obj) (m : (M.obj a).V) (x : (L.obj a).V)
    (hm_deg : m ∈ (M.obj a).deg 0 0) (hm_d : (M.obj a).d m = 0)
    (hx_deg : x ∈ (L.obj a).deg 0 0) (hx_d : (L.obj a).d x = 0) :
    GComplex.Hom (barTensor N K) ((barTensor M L).tensor (barTensor N K)) where
  f := TensorProduct.mk k (barTensor M L).V (barTensor N K).V ((barPair M L a).f (m ⊗ₜ[k] x))
  comm := LinearMap.ext fun z => by
    have hmx_deg : (barPair M L a).f (m ⊗ₜ[k] x) ∈ (barTensor M L).deg 0 0 :=
      (barPair M L a).deg_le 0 0 (GComplex.tmul_mem_tensorDeg _ _ hm_deg hx_deg rfl rfl)
    have hmx_d : (barTensor M L).d ((barPair M L a).f (m ⊗ₜ[k] x)) = 0 := by
      rw [← (barPair M L a).comm_apply, GComplex.tensor_d_tmul, hm_d, hx_d,
        zero_tmul, tmul_zero, add_zero, map_zero]
    have hmx_sgn : (barTensor M L).sgn ((barPair M L a).f (m ⊗ₜ[k] x)) =
        (barPair M L a).f (m ⊗ₜ[k] x) := by
      rw [(barTensor M L).sgn_deg 0 0 _ hmx_deg, Int.negOnePow_zero, Units.val_one, one_smul]
    change (barPair M L a).f (m ⊗ₜ[k] x) ⊗ₜ[k] (barTensor N K).d z =
      ((barTensor M L).tensor (barTensor N K)).d ((barPair M L a).f (m ⊗ₜ[k] x) ⊗ₜ[k] z)
    rw [GComplex.tensor_d_tmul, hmx_d, zero_tmul, zero_add, hmx_sgn]
  deg_le h q z hz := GComplex.tmul_mem_tensorDeg (barTensor M L) (barTensor N K)
    ((barPair M L a).deg_le 0 0 (GComplex.tmul_mem_tensorDeg _ _ hm_deg hx_deg rfl rfl))
    hz (zero_add h) (zero_add q)

/-- Chain map inserting a closed degree-`(0, 0)` length-zero pair on the right of a two-sided
bar tensor. -/
def barPairInsertRightHom {C D : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (L : C.LeftModule) (K : D.LeftModule)
    (b : D.Obj) (n : (N.obj b).V) (y : (K.obj b).V)
    (hn_deg : n ∈ (N.obj b).deg 0 0) (hn_d : (N.obj b).d n = 0)
    (hy_deg : y ∈ (K.obj b).deg 0 0) (hy_d : (K.obj b).d y = 0) :
    GComplex.Hom (barTensor M L) ((barTensor M L).tensor (barTensor N K)) where
  f := (TensorProduct.mk k (barTensor M L).V (barTensor N K).V).flip
    ((barPair N K b).f (n ⊗ₜ[k] y))
  comm := LinearMap.ext fun z => by
    have hny_d : (barTensor N K).d ((barPair N K b).f (n ⊗ₜ[k] y)) = 0 := by
      rw [← (barPair N K b).comm_apply, GComplex.tensor_d_tmul, hn_d, hy_d,
        zero_tmul, tmul_zero, add_zero, map_zero]
    change (barTensor M L).d z ⊗ₜ[k] (barPair N K b).f (n ⊗ₜ[k] y) =
      ((barTensor M L).tensor (barTensor N K)).d (z ⊗ₜ[k] (barPair N K b).f (n ⊗ₜ[k] y))
    rw [GComplex.tensor_d_tmul, hny_d, tmul_zero, add_zero]
  deg_le h q z hz := GComplex.tmul_mem_tensorDeg (barTensor M L) (barTensor N K)
    hz ((barPair N K b).deg_le 0 0 (GComplex.tmul_mem_tensorDeg _ _ hn_deg hy_deg rfl rfl))
    (add_zero h) (add_zero q)

/-- Strict left unit law for `barTensorShuffle` as an equality of `GComplex.Hom` chain maps. -/
theorem barTensorShuffle_unitLeft_hom {C D : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (L : C.LeftModule) (K : D.LeftModule)
    (a : C.Obj) (m : (M.obj a).V) (x : (L.obj a).V)
    (hm_deg : m ∈ (M.obj a).deg 0 0) (hm_d : (M.obj a).d m = 0)
    (hx_deg : x ∈ (L.obj a).deg 0 0) (hx_d : (L.obj a).d x = 0) :
    (barTensorShuffle M N L K).comp
        (barPairInsertLeftHom M N L K a m x hm_deg hm_d hx_deg hx_d) =
      (inlFunctor C D a).pushBarTensor
        (inlBoxtimesRightHom M N a m hm_deg hm_d) (inlBoxtimesLeftHom L K a x hx_deg hx_d) :=
  GComplex.Hom.ext <| LinearMap.ext fun z =>
    barTensorShuffle_unitLeft M N L K a m x hm_deg hm_d hx_deg hx_d z

/-- Strict right unit law for `barTensorShuffle` as an equality of `GComplex.Hom` chain maps. -/
theorem barTensorShuffle_unitRight_hom {C D : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (L : C.LeftModule) (K : D.LeftModule)
    (b : D.Obj) (n : (N.obj b).V) (y : (K.obj b).V)
    (hn_deg : n ∈ (N.obj b).deg 0 0) (hn_d : (N.obj b).d n = 0)
    (hy_deg : y ∈ (K.obj b).deg 0 0) (hy_d : (K.obj b).d y = 0) :
    (barTensorShuffle M N L K).comp
        (barPairInsertRightHom M N L K b n y hn_deg hn_d hy_deg hy_d) =
      (inrFunctor C D b).pushBarTensor
        (inrBoxtimesRightHom M N b n hn_deg hn_d) (inrBoxtimesLeftHom L K b y hy_deg hy_d) :=
  GComplex.Hom.ext <| LinearMap.ext fun z =>
    barTensorShuffle_unitRight M N L K b n y hn_deg hn_d hy_deg hy_d z

/-- Braiding exchanges the left-unit slice pushforward (`inlFunctor`) with the right-unit slice
pushforward (`inrFunctor`) on the nose as chain maps. -/
theorem barTensorSwap_unitLeft_eq_unitRight {C D : DGCat k}
    (M : C.RightModule) (N : D.RightModule) (L : C.LeftModule) (K : D.LeftModule)
    (a : C.Obj) (m : (M.obj a).V) (x : (L.obj a).V)
    (hm_deg : m ∈ (M.obj a).deg 0 0) (hm_d : (M.obj a).d m = 0)
    (hx_deg : x ∈ (L.obj a).deg 0 0) (hx_d : (L.obj a).d x = 0) :
    (barTensorSwap M N L K).comp
        ((inlFunctor C D a).pushBarTensor
          (inlBoxtimesRightHom M N a m hm_deg hm_d) (inlBoxtimesLeftHom L K a x hx_deg hx_d)) =
      (inrFunctor D C a).pushBarTensor
        (inrBoxtimesRightHom N M a m hm_deg hm_d) (inrBoxtimesLeftHom K L a x hx_deg hx_d) := by
  rw [← barTensorShuffle_unitLeft_hom, ← barTensorShuffle_unitRight_hom, ← hom_comp_assoc,
    barTensorShuffle_braid, hom_comp_assoc]
  refine congrArg (barTensorShuffle N M K L).comp ?_
  refine GComplex.Hom.ext ((barTensor N K).hom_ext fun hz qz z hz_mem => ?_)
  have hmx_deg : (barPair M L a).f (m ⊗ₜ[k] x) ∈ (barTensor M L).deg 0 0 :=
    (barPair M L a).deg_le 0 0 (GComplex.tmul_mem_tensorDeg _ _ hm_deg hx_deg rfl rfl)
  change GComplex.koszul (barTensor M L) (barTensor N K)
      ((barPair M L a).f (m ⊗ₜ[k] x) ⊗ₜ[k] z) =
    z ⊗ₜ[k] (barPair M L a).f (m ⊗ₜ[k] x)
  rw [GComplex.koszul_tmul (barTensor M L) (barTensor N K) hmx_deg hz_mem, zero_mul,
    Int.negOnePow_zero, Units.val_one, one_smul]

/-! ### 4b. External tensor product of strict bimodule maps and the strict bimodule interchange -/

/-- External tensor product of two strict bimodule maps `φ₁ ⊠ φ₂ : P₁ ⊠ P₂ → P₁' ⊠ P₂'`. -/
def bimoduleHomBoxtimes {C₁ D₁ C₂ D₂ : DGCat k}
    {P₁ P₁' : Bimodule C₁ D₁} {P₂ P₂' : Bimodule C₂ D₂}
    (φ₁ : Bimodule.Hom P₁ P₁') (φ₂ : Bimodule.Hom P₂ P₂') :
    Bimodule.Hom (P₁.boxtimes P₂) (P₁'.boxtimes P₂') where
  app c d := (φ₁.app c.1 d.1).tensorMap (φ₂.app c.2 d.2)
  natural_right a b d x f := by
    let l := ((φ₁.app a.1 d.1).tensorMap (φ₂.app a.2 d.2)).f ∘ₗ
      (boxtimesRightActHom (P₁.right d.1) (P₂.right d.2) a b).f
    let r := (boxtimesRightActHom (P₁'.right d.1) (P₂'.right d.2) a b).f ∘ₗ
      TensorProduct.map ((φ₁.app b.1 d.1).tensorMap (φ₂.app b.2 d.2)).f LinearMap.id
    suffices h : l = r from LinearMap.congr_fun h (x ⊗ₜ[k] f)
    refine GComplex.tensor_hom_ext₂ (P₁.obj b.1 d.1) (P₂.obj b.2 d.2)
      (C₁.Hom a.1 b.1) (C₂.Hom a.2 b.2)
      fun hm qm hn qn hf qf hg qg m n f₁ f₂ _ hn_mem hf_mem _ => ?_
    change ((φ₁.app a.1 d.1).tensorMap (φ₂.app a.2 d.2)).f
        ((boxtimesRightActHom (P₁.right d.1) (P₂.right d.2) a b).f
          ((m ⊗ₜ[k] n) ⊗ₜ[k] (f₁ ⊗ₜ[k] f₂))) =
      (boxtimesRightActHom (P₁'.right d.1) (P₂'.right d.2) a b).f
        ((((φ₁.app b.1 d.1).f m) ⊗ₜ[k] ((φ₂.app b.2 d.2).f n)) ⊗ₜ[k] (f₁ ⊗ₜ[k] f₂))
    rw [boxtimesRightActHom_tmul (P₁.right d.1) (P₂.right d.2) a b m f₂ hn_mem hf_mem,
      boxtimesRightActHom_tmul (P₁'.right d.1) (P₂'.right d.2) a b _ f₂
        ((φ₂.app b.2 d.2).deg_le _ _ hn_mem) hf_mem, map_zsmul]
    exact congrArg ((Int.negOnePow (hn * hf) : ℤ) • ·)
      (congrArg₂ (fun u v => u ⊗ₜ[k] v)
        (φ₁.natural_right a.1 b.1 d.1 m f₁) (φ₂.natural_right a.2 b.2 d.2 n f₂))
  natural_left c d e g x := by
    let l := ((φ₁.app c.1 e.1).tensorMap (φ₂.app c.2 e.2)).f ∘ₗ
      (boxtimesActHom (P₁.left c.1) (P₂.left c.2) d e).f
    let r := (boxtimesActHom (P₁'.left c.1) (P₂'.left c.2) d e).f ∘ₗ
      TensorProduct.map LinearMap.id ((φ₁.app c.1 d.1).tensorMap (φ₂.app c.2 d.2)).f
    suffices h : l = r from LinearMap.congr_fun h (g ⊗ₜ[k] x)
    refine GComplex.tensor_hom_ext₂ (D₁.Hom d.1 e.1) (D₂.Hom d.2 e.2)
      (P₁.obj c.1 d.1) (P₂.obj c.2 d.2)
      fun hf qf hg qg hx qx hy qy g₁ g₂ x₁ x₂ _ hg_mem hx_mem _ => ?_
    change ((φ₁.app c.1 e.1).tensorMap (φ₂.app c.2 e.2)).f
        ((boxtimesActHom (P₁.left c.1) (P₂.left c.2) d e).f
          ((g₁ ⊗ₜ[k] g₂) ⊗ₜ[k] (x₁ ⊗ₜ[k] x₂))) =
      (boxtimesActHom (P₁'.left c.1) (P₂'.left c.2) d e).f
        ((g₁ ⊗ₜ[k] g₂) ⊗ₜ[k] (((φ₁.app c.1 d.1).f x₁) ⊗ₜ[k] ((φ₂.app c.2 d.2).f x₂)))
    rw [boxtimesActHom_tmul (P₁.left c.1) (P₂.left c.2) d e g₁ x₂ hg_mem hx_mem,
      boxtimesActHom_tmul (P₁'.left c.1) (P₂'.left c.2) d e g₁ _ hg_mem
        ((φ₁.app c.1 d.1).deg_le _ _ hx_mem), map_zsmul]
    exact congrArg ((Int.negOnePow (hg * hx) : ℤ) • ·)
      (congrArg₂ (fun u v => u ⊗ₜ[k] v)
        (φ₁.natural_left c.1 d.1 e.1 g₁ x₁) (φ₂.natural_left c.2 d.2 e.2 g₂ x₂))

/-- External tensor product of bimodule maps preserves identities. -/
@[simp] theorem bimoduleHomBoxtimes_id {C₁ D₁ C₂ D₂ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (P₂ : Bimodule C₂ D₂) :
    bimoduleHomBoxtimes (Bimodule.Hom.id P₁) (Bimodule.Hom.id P₂) =
      Bimodule.Hom.id (P₁.boxtimes P₂) := by
  refine Bimodule.Hom.ext fun c d x => LinearMap.congr_fun ?_ x
  exact TensorProduct.ext' (M := (P₁.obj c.1 d.1).V) (N := (P₂.obj c.2 d.2).V) fun _ _ => rfl

/-- External tensor product of bimodule maps preserves vertical composition. -/
theorem bimoduleHomBoxtimes_comp {C₁ D₁ C₂ D₂ : DGCat k}
    {P₁ Q₁ R₁ : Bimodule C₁ D₁} {P₂ Q₂ R₂ : Bimodule C₂ D₂}
    (φ₁ : Bimodule.Hom P₁ Q₁) (ψ₁ : Bimodule.Hom Q₁ R₁)
    (φ₂ : Bimodule.Hom P₂ Q₂) (ψ₂ : Bimodule.Hom Q₂ R₂) :
    (bimoduleHomBoxtimes ψ₁ ψ₂).comp (bimoduleHomBoxtimes φ₁ φ₂) =
      bimoduleHomBoxtimes (ψ₁.comp φ₁) (ψ₂.comp φ₂) := by
  refine Bimodule.Hom.ext fun c d x => LinearMap.congr_fun ?_ x
  exact TensorProduct.ext' (M := (P₁.obj c.1 d.1).V) (N := (P₂.obj c.2 d.2).V) fun _ _ => rfl

/-- Apply a residual source arrow `f : C(a, b)` to every length summand of a bar tail
`barTailInternal (P.left b) d`. -/
def actTail {C D : DGCat k} (P : Bimodule C D) (a b : C.Obj) (f : (C.Hom a b).V) (d : D.Obj) :
    (barTailInternal (P.left b) d).V →ₗ[k] (barTailInternal (P.left a) d).V :=
  DirectSum.toModule k ℕ _ fun n =>
    barTailIncl (P.left a) d n ∘ₗ
      mapT false (L := P.left b) (L' := P.left a)
        (fun d' => ((P.right d').actR a b).flip f) n d

theorem actTail_incl {C D : DGCat k} (P : Bimodule C D) (a b : C.Obj) (f : (C.Hom a b).V)
    (d : D.Obj) (n : ℕ) (t : (barT (P.left b) n d).V) :
    actTail P a b f d (barTailIncl (P.left b) d n t) =
      barTailIncl (P.left a) d n
        (mapT false (L := P.left b) (L' := P.left a)
          (fun d' => ((P.right d').actR a b).flip f) n d t) := by
  have hx := lof_dec_irrel (k := k) (N := fun i => (barT (P.left b) i d).V)
    (fun i j => Classical.propDecidable (i = j)) instDecidableEqNat n t
  rw [show barTailIncl (P.left b) d n t =
    DirectSum.lof k ℕ (fun i => (barT (P.left b) i d).V) n t from hx]
  exact DirectSum.toModule_lof _ _ _

theorem actTail_prepend {C D : DGCat k} (P : Bimodule C D) (a b : C.Obj) (f : (C.Hom a b).V)
    (d d' : D.Obj) (g : (D.Hom d' d).V) (z : (barTailInternal (P.left b) d').V) :
    actTail P a b f d (tailPrepend (P.left b) d d' g z) =
      tailPrepend (P.left a) d d' g (actTail P a b f d' z) := by
  suffices h : actTail P a b f d ∘ₗ tailPrepend (P.left b) d d' g =
      tailPrepend (P.left a) d d' g ∘ₗ actTail P a b f d' from LinearMap.congr_fun h z
  refine GComplex.sum_ext (A := fun n => barT (P.left b) n d') fun n y => ?_
  change actTail P a b f d (tailPrepend (P.left b) d d' g (barTailIncl (P.left b) d' n y)) =
    tailPrepend (P.left a) d d' g (actTail P a b f d' (barTailIncl (P.left b) d' n y))
  rw [tailPrepend_incl, actTail_incl, actTail_incl, tailPrepend_incl]
  change barTailIncl (P.left a) d (n + 1)
      (mapStep false (mapT false (L := P.left b) (L' := P.left a)
        (fun e => ((P.right e).actR a b).flip f) n) d (barGen D (barT (P.left b) n) d d' g y)) = _
  rw [mapStep_gen, spar_false]

theorem actTail_mem {C D : DGCat k} (P : Bimodule C D) (a b : C.Obj) {f : (C.Hom a b).V}
    (d : D.Obj) {z : (barTailInternal (P.left b) d).V} {hf qf hz qz : ℤ}
    (hf_mem : f ∈ (C.Hom a b).deg hf qf) (hz_mem : z ∈ (barTailInternal (P.left b) d).deg hz qz) :
    actTail P a b f d z ∈ (barTailInternal (P.left a) d).deg (hz + hf) (qz + qf) := by
  refine (GComplex.sum_deg_le (A := fun n => barT (P.left b) n d)
    (S := ((barTailInternal (P.left a) d).deg (hz + hf) (qz + qf)).comap (actTail P a b f d))
    fun n y hy => ?_) hz_mem
  change actTail P a b f d (barTailIncl (P.left b) d n y) ∈
    (barTailInternal (P.left a) d).deg (hz + hf) (qz + qf)
  rw [actTail_incl]
  refine GComplex.sumIncl_mem (fun i => barT (P.left a) i d) n ?_
  have hb := mapT_bideg false hf qf (L := P.left b) (L' := P.left a)
    (fun d' => ((P.right d').actR a b).flip f)
    (fun d' _ _ p hp => (P.right d').actR_mem a b hp hf_mem rfl rfl) n d hz qz y hy
  simpa only [add_comm hf hz, add_comm qf qz] using hb

theorem barActR_embed {C D : DGCat k} (P : Bimodule C D) (M : D.RightModule)
    (a b : C.Obj) (d : D.Obj) (m : (M.obj d).V) (z : (barTailInternal (P.left b) d).V)
    (f : (C.Hom a b).V) :
    P.barActR M a b (barTailEmbed M (P.left b) d m z) f =
      barTailEmbed M (P.left a) d m (actTail P a b f d z) := by
  suffices h : (P.barActR M a b).flip f ∘ₗ barTailEmbed M (P.left b) d m =
      barTailEmbed M (P.left a) d m ∘ₗ actTail P a b f d from LinearMap.congr_fun h z
  refine GComplex.sum_ext (A := fun n => barT (P.left b) n d) fun n y => ?_
  change P.barActR M a b (barTailEmbed M (P.left b) d m (barTailIncl (P.left b) d n y)) f =
    barTailEmbed M (P.left a) d m (actTail P a b f d (barTailIncl (P.left b) d n y))
  rw [barTailEmbed_incl, actTail_incl, barTailEmbed_incl, ← barLayerIncl_eq, ← barLayerIncl_eq]
  change barMapV false M (L := P.left b) (L' := P.left a)
      (fun d' => ((P.right d').actR a b).flip f)
      (barLayerIncl M (P.left b) n (layerGen M (barT (P.left b) n) d m y)) = _
  erw [barMapV_incl, mapLayerW_gen, par_false]

theorem barActL_embed {C D E : DGCat k} (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (e f : E.Obj) (d : D.Obj) (g : (E.Hom e f).V)
    (q : (Q.obj d e).V) (z : (barTailInternal (P.left c) d).V) :
    P.barActL Q c e f g (barTailEmbed (Q.right e) (P.left c) d q z) =
      barTailEmbed (Q.right f) (P.left c) d ((Q.left d).actL e f g q) z := by
  suffices h : P.barActL Q c e f g ∘ₗ barTailEmbed (Q.right e) (P.left c) d q =
      barTailEmbed (Q.right f) (P.left c) d ((Q.left d).actL e f g q) from LinearMap.congr_fun h z
  refine GComplex.sum_ext (A := fun n => barT (P.left c) n d) fun n y => ?_
  change P.barActL Q c e f g (barTailEmbed (Q.right e) (P.left c) d q
      (barTailIncl (P.left c) d n y)) =
    barTailEmbed (Q.right f) (P.left c) d ((Q.left d).actL e f g q) (barTailIncl (P.left c) d n y)
  rw [barTailEmbed_incl, barTailEmbed_incl, ← barLayerIncl_eq, ← barLayerIncl_eq]
  change barMapFirst (M := Q.right e) (M' := Q.right f)
      (fun d' => (Q.left d').actL e f g) (P.left c)
      (barLayerIncl (Q.right e) (P.left c) n (layerGen (Q.right e) (barT (P.left c) n) d q y)) = _
  rw [barMapFirst_incl, mapFirstLayerW_gen]
  rfl

set_option maxHeartbeats 1600000 in
-- The length induction checks all three shuffle branches on homogeneous bar-tail generators.
/-- Exact Koszul-signed commutation of `actTail` with `ezTotal` on bar-tail inclusions. -/
private theorem actTail_ezIncl {C₁ D₁ C₂ D₂ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (P₂ : Bimodule C₂ D₂)
    (a₁ b₁ : C₁.Obj) (a₂ b₂ : C₂.Obj)
    {f₁ : (C₁.Hom a₁ b₁).V} {f₂ : (C₂.Hom a₂ b₂).V}
    {hf₁ qf₁ hf₂ qf₂ : ℤ}
    (hf₁_mem : f₁ ∈ (C₁.Hom a₁ b₁).deg hf₁ qf₁)
    (hf₂_mem : f₂ ∈ (C₂.Hom a₂ b₂).deg hf₂ qf₂) :
    ∀ (n : ℕ) {r s : ℕ}, r + s = n → ∀ (d₁ : D₁.Obj) (d₂ : D₂.Obj)
      {hu qu hv qv : ℤ} {u : (barT (P₁.left b₁) r d₁).V} {v : (barT (P₂.left b₂) s d₂).V},
      u ∈ (barT (P₁.left b₁) r d₁).deg hu qu → v ∈ (barT (P₂.left b₂) s d₂).deg hv qv →
      actTail (P₁.boxtimes P₂) (a₁, a₂) (b₁, b₂) (f₁ ⊗ₜ[k] f₂) (d₁, d₂)
          (ezTotal (P₁.left b₁) (P₂.left b₂) d₁ d₂
            (barTailIncl (P₁.left b₁) d₁ r u) (barTailIncl (P₂.left b₂) d₂ s v)) =
        (Int.negOnePow (hv * hf₁) : ℤ) •
          ezTotal (P₁.left a₁) (P₂.left a₂) d₁ d₂
            (actTail P₁ a₁ b₁ f₁ d₁ (barTailIncl (P₁.left b₁) d₁ r u))
            (actTail P₂ a₂ b₂ f₂ d₂ (barTailIncl (P₂.left b₂) d₂ s v))
  | n, r, s, hn, d₁, d₂, hu, qu, hv, qv, u, v, hu_mem, hv_mem => by
    let A := actTail (P₁.boxtimes P₂) (a₁, a₂) (b₁, b₂) (f₁ ⊗ₜ[k] f₂) (d₁, d₂)
    let u₀ := barTailIncl (P₁.left b₁) d₁ r u
    let v₀ := barTailIncl (P₂.left b₂) d₂ s v
    let u₁ := actTail P₁ a₁ b₁ f₁ d₁ u₀
    let v₁ := actTail P₂ a₂ b₂ f₂ d₂ v₀
    let ε : ℤ := Int.negOnePow (hv * hf₁)
    have h₀ : A (ezZeroPart (P₁.left b₁) (P₂.left b₂) d₁ d₂ u₀ v₀) =
        ε • ezZeroPart (P₁.left a₁) (P₂.left a₂) d₁ d₂ u₁ v₁ := by
      dsimp only [u₀, v₀, u₁, v₁]
      rw [actTail_incl, actTail_incl, ezZeroPart_incl, ezZeroPart_incl]
      cases r <;> cases s
      · dsimp only [A]
        erw [actTail_incl]
        change barTailIncl ((P₁.boxtimes P₂).left (a₁, a₂)) (d₁, d₂) 0
            ((boxtimesRightActHom (P₁.right d₁) (P₂.right d₂) (a₁, a₂) (b₁, b₂)).f
              ((u ⊗ₜ[k] v) ⊗ₜ[k] (f₁ ⊗ₜ[k] f₂))) =
          ε • barTailIncl ((P₁.boxtimes P₂).left (a₁, a₂)) (d₁, d₂) 0
            ((P₁.right d₁).actR a₁ b₁ u f₁ ⊗ₜ[k] (P₂.right d₂).actR a₂ b₂ v f₂)
        rw [boxtimesRightActHom_tmul (P₁.right d₁) (P₂.right d₂) (a₁, a₂) (b₁, b₂) u f₂
          hv_mem hf₁_mem, map_zsmul]
        rfl
      all_goals rw [map_zero, smul_zero]
    have hL : A (ezLeftPart (P₁.left b₁) (P₂.left b₂) d₁ d₂ u₀ v₀) =
        ε • ezLeftPart (P₁.left a₁) (P₂.left a₂) d₁ d₂ u₁ v₁ := by
      rcases r with _ | r
      · dsimp only [u₀, u₁]
        rw [actTail_incl, ezLeftPart_incl_zero, ezLeftPart_incl_zero, map_zero, smul_zero]
      · let fM := A ∘ₗ (ezLeftPart (P₁.left b₁) (P₂.left b₂) d₁ d₂).flip v₀ ∘ₗ
          barTailIncl (P₁.left b₁) d₁ (r + 1)
        let gM := (ε : k) • ((ezLeftPart (P₁.left a₁) (P₂.left a₂) d₁ d₂).flip v₁ ∘ₗ
          actTail P₁ a₁ b₁ f₁ d₁ ∘ₗ barTailIncl (P₁.left b₁) d₁ (r + 1))
        suffices h : u ∈ LinearMap.eqLocus fM gM from h.trans (Int.cast_smul_eq_zsmul k _ _)
        refine (barStep_deg_le (S := LinearMap.eqLocus fM gM)
          fun d₁' hg qg g' u' _ hu'_mem => ?_) hu_mem
        change A (ezLeftPart (P₁.left b₁) (P₂.left b₂) d₁ d₂
            (barTailIncl (P₁.left b₁) d₁ (r + 1)
              (barGen D₁ (barT (P₁.left b₁) r) d₁ d₁' g' u')) v₀) =
          (ε : k) • ezLeftPart (P₁.left a₁) (P₂.left a₂) d₁ d₂
            (actTail P₁ a₁ b₁ f₁ d₁
              (barTailIncl (P₁.left b₁) d₁ (r + 1)
                (barGen D₁ (barT (P₁.left b₁) r) d₁ d₁' g' u'))) v₁
        dsimp only [A, v₀, v₁]
        rw [Int.cast_smul_eq_zsmul, ← tailPrepend_incl, actTail_prepend,
          ezLeftPart_prepend, ezLeftPart_prepend]
        erw [actTail_prepend (P₁.boxtimes P₂) (a₁, a₂) (b₁, b₂) (f₁ ⊗ₜ[k] f₂) (d₁, d₂) (d₁', d₂)]
        rw [actTail_ezIncl P₁ P₂ a₁ b₁ a₂ b₂ hf₁_mem hf₂_mem (r + s) rfl d₁' d₂ hu'_mem hv_mem,
          map_zsmul]
        rfl
    have hR : A (ezRightPart (P₁.left b₁) (P₂.left b₂) d₁ d₂ u₀ v₀) =
        ε • ezRightPart (P₁.left a₁) (P₂.left a₂) d₁ d₂ u₁ v₁ := by
      rcases s with _ | s
      · dsimp only [v₀, v₁]
        rw [actTail_incl, ezRightPart_incl_zero, ezRightPart_incl_zero, map_zero, smul_zero]
      · let fM := A ∘ₗ ezRightPart (P₁.left b₁) (P₂.left b₂) d₁ d₂ u₀ ∘ₗ
          barTailIncl (P₂.left b₂) d₂ (s + 1)
        let gM := (ε : k) • (ezRightPart (P₁.left a₁) (P₂.left a₂) d₁ d₂ u₁ ∘ₗ
          actTail P₂ a₂ b₂ f₂ d₂ ∘ₗ barTailIncl (P₂.left b₂) d₂ (s + 1))
        suffices h : v ∈ LinearMap.eqLocus fM gM from h.trans (Int.cast_smul_eq_zsmul k _ _)
        refine (barStep_deg_le (S := LinearMap.eqLocus fM gM)
          fun d₂' hh qh h' v' hh_mem hv'_mem => ?_) hv_mem
        change A (ezRightPart (P₁.left b₁) (P₂.left b₂) d₁ d₂ u₀
            (barTailIncl (P₂.left b₂) d₂ (s + 1)
              (barGen D₂ (barT (P₂.left b₂) s) d₂ d₂' h' v'))) =
          (ε : k) • ezRightPart (P₁.left a₁) (P₂.left a₂) d₁ d₂ u₁
            (actTail P₂ a₂ b₂ f₂ d₂
              (barTailIncl (P₂.left b₂) d₂ (s + 1)
                (barGen D₂ (barT (P₂.left b₂) s) d₂ d₂' h' v')))
        have hu₀ := GComplex.sumIncl_mem (fun i => barT (P₁.left b₁) i d₁) r hu_mem
        have hu₁ := actTail_mem P₁ a₁ b₁ d₁ hf₁_mem hu₀
        dsimp only [A, u₀, u₁]
        rw [Int.cast_smul_eq_zsmul, ← tailPrepend_incl, actTail_prepend,
          ezRightPart_prepend (P₁.left b₁) (P₂.left b₂) d₁ d₂ d₂' _ hu₀ hh_mem,
          ezRightPart_prepend (P₁.left a₁) (P₂.left a₂) d₁ d₂ d₂' _ hu₁ hh_mem,
          map_zsmul]
        erw [actTail_prepend (P₁.boxtimes P₂) (a₁, a₂) (b₁, b₂) (f₁ ⊗ₜ[k] f₂) (d₁, d₂) (d₁, d₂')]
        rw [actTail_ezIncl P₁ P₂ a₁ b₁ a₂ b₂ hf₁_mem hf₂_mem (r + s) rfl d₁ d₂' hu_mem hv'_mem,
          map_zsmul, smul_smul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
          ← Units.val_mul, ← Int.negOnePow_add]
        dsimp only [ε]
        exact congrArg (· • _) (BarShuffle.negOnePow_congr_even'
          (hu * (hh + 1 - 1) + (hv - hh) * hf₁)
          (hv * hf₁ + (hu + hf₁) * (hh + 1 - 1)) (-hh * hf₁) (by ring))
    change A (ezTotal (P₁.left b₁) (P₂.left b₂) d₁ d₂ u₀ v₀) =
      ε • ezTotal (P₁.left a₁) (P₂.left a₂) d₁ d₂ u₁ v₁
    rw [ezTotal_apply_parts (P₁.left b₁), map_add, map_add, h₀, hL, hR,
      ezTotal_apply_parts (P₁.left a₁), smul_add, smul_add]
termination_by n _ _ _ _ _ _ _ _ _ _ _ _ _ => n
decreasing_by all_goals omega

/-- Exact Koszul-signed commutation of `actTail` with `ezTotal` on arbitrary homogeneous tails. -/
theorem actTail_ezTotal {C₁ D₁ C₂ D₂ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (P₂ : Bimodule C₂ D₂)
    (a₁ b₁ : C₁.Obj) (a₂ b₂ : C₂.Obj) (d₁ : D₁.Obj) (d₂ : D₂.Obj)
    {f₁ : (C₁.Hom a₁ b₁).V} {f₂ : (C₂.Hom a₂ b₂).V}
    {u : (barTailInternal (P₁.left b₁) d₁).V} {v : (barTailInternal (P₂.left b₂) d₂).V}
    {hf₁ qf₁ hf₂ qf₂ hu qu hv qv : ℤ}
    (hf₁_mem : f₁ ∈ (C₁.Hom a₁ b₁).deg hf₁ qf₁)
    (hf₂_mem : f₂ ∈ (C₂.Hom a₂ b₂).deg hf₂ qf₂)
    (hu_mem : u ∈ (barTailInternal (P₁.left b₁) d₁).deg hu qu)
    (hv_mem : v ∈ (barTailInternal (P₂.left b₂) d₂).deg hv qv) :
    actTail (P₁.boxtimes P₂) (a₁, a₂) (b₁, b₂) (f₁ ⊗ₜ[k] f₂) (d₁, d₂)
        (ezTotal (P₁.left b₁) (P₂.left b₂) d₁ d₂ u v) =
      (Int.negOnePow (hv * hf₁) : ℤ) •
        ezTotal (P₁.left a₁) (P₂.left a₂) d₁ d₂
          (actTail P₁ a₁ b₁ f₁ d₁ u) (actTail P₂ a₂ b₂ f₂ d₂ v) := by
  let A := actTail (P₁.boxtimes P₂) (a₁, a₂) (b₁, b₂) (f₁ ⊗ₜ[k] f₂) (d₁, d₂)
  let ε : ℤ := Int.negOnePow (hv * hf₁)
  let fM := A ∘ₗ (ezTotal (P₁.left b₁) (P₂.left b₂) d₁ d₂).flip v
  let gM := (ε : k) • ((ezTotal (P₁.left a₁) (P₂.left a₂) d₁ d₂).flip
    (actTail P₂ a₂ b₂ f₂ d₂ v) ∘ₗ actTail P₁ a₁ b₁ f₁ d₁)
  suffices h : u ∈ LinearMap.eqLocus fM gM from h.trans (Int.cast_smul_eq_zsmul k _ _)
  refine (GComplex.sum_deg_le (A := fun r => barT (P₁.left b₁) r d₁)
    (S := LinearMap.eqLocus fM gM) fun r u' hu' => ?_) hu_mem
  let u₀ := barTailIncl (P₁.left b₁) d₁ r u'
  let f' := A ∘ₗ ezTotal (P₁.left b₁) (P₂.left b₂) d₁ d₂ u₀
  let g' := (ε : k) • (ezTotal (P₁.left a₁) (P₂.left a₂) d₁ d₂ (actTail P₁ a₁ b₁ f₁ d₁ u₀) ∘ₗ
    actTail P₂ a₂ b₂ f₂ d₂)
  change v ∈ LinearMap.eqLocus f' g'
  refine (GComplex.sum_deg_le (A := fun s => barT (P₂.left b₂) s d₂)
    (S := LinearMap.eqLocus f' g') fun s v' hv' => ?_) hv_mem
  exact (actTail_ezIncl P₁ P₂ a₁ b₁ a₂ b₂ hf₁_mem hf₂_mem (r + s) rfl d₁ d₂ hu' hv').trans
    (Int.cast_smul_eq_zsmul k _ _).symm

/-- `barTensorShuffle` commutes strictly with the residual left `(E₁ ⊗ E₂)` action in every
bidegree and bar length. -/
theorem barTensorShuffle_natural_left {C₁ D₁ E₁ C₂ D₂ E₂ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁) (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂)
    (c : (C₁.tensor C₂).Obj) (e f : (E₁.tensor E₂).Obj)
    (g : ((E₁.tensor E₂).Hom e f).V)
    (x : (((P₁.tensor Q₁).boxtimes (P₂.tensor Q₂)).obj c e).V) :
    (barTensorShuffle (Q₁.right f.1) (Q₂.right f.2) (P₁.left c.1) (P₂.left c.2)).f
        (((P₁.tensor Q₁).boxtimes (P₂.tensor Q₂)).act c e f |>.f (g ⊗ₜ[k] x)) =
      (((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).act c e f).f
        (g ⊗ₜ[k] (barTensorShuffle (Q₁.right e.1) (Q₂.right e.2) (P₁.left c.1) (P₂.left c.2)).f x)
    := by
  let U := barTensor (Q₁.right e.1) (P₁.left c.1)
  let V := barTensor (Q₂.right e.2) (P₂.left c.2)
  let lhs : ((E₁.Hom e.1 f.1).tensor (E₂.Hom e.2 f.2)).V →ₗ[k] (U.tensor V).V →ₗ[k]
      (barTensor ((Q₁.right f.1).boxtimes (Q₂.right f.2))
        ((P₁.left c.1).boxtimes (P₂.left c.2))).V :=
    LinearMap.compr₂ (TensorProduct.mk k _ _)
      ((barTensorShuffle (Q₁.right f.1) (Q₂.right f.2) (P₁.left c.1) (P₂.left c.2)).f ∘ₗ
        (((P₁.tensor Q₁).boxtimes (P₂.tensor Q₂)).act c e f).f)
  let rhs : ((E₁.Hom e.1 f.1).tensor (E₂.Hom e.2 f.2)).V →ₗ[k] (U.tensor V).V →ₗ[k]
      (barTensor ((Q₁.right f.1).boxtimes (Q₂.right f.2))
        ((P₁.left c.1).boxtimes (P₂.left c.2))).V :=
    LinearMap.compr₂ (TensorProduct.mk k _ _)
      ((((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).act c e f).f ∘ₗ
        TensorProduct.map LinearMap.id
          (barTensorShuffle (Q₁.right e.1) (Q₂.right e.2) (P₁.left c.1) (P₂.left c.2)).f)
  suffices h : lhs = rhs from LinearMap.congr_fun (LinearMap.congr_fun h g) x
  refine GComplex.tensor_hom_ext (E₁.Hom e.1 f.1) (E₂.Hom e.2 f.2)
    fun hg₁ qg₁ hg₂ qg₂ g₁ g₂ _ hg₂_mem => ?_
  refine TensorProduct.ext' fun u v => ?_
  let fU := lhs (g₁ ⊗ₜ[k] g₂) ∘ₗ (TensorProduct.mk k U.V V.V).flip v
  let gU := rhs (g₁ ⊗ₜ[k] g₂) ∘ₗ (TensorProduct.mk k U.V V.V).flip v
  suffices hU : fU = gU from LinearMap.congr_fun hU u
  refine barSum_embed_ext (M := Q₁.right e.1) (L := P₁.left c.1)
    fun d₁ q₁ z₁ hq₁ qq₁ hz₁ qz₁ hq₁_mem hz₁_mem => ?_
  let u₀ := barTailEmbed (Q₁.right e.1) (P₁.left c.1) d₁ q₁ z₁
  let fV := lhs (g₁ ⊗ₜ[k] g₂) ∘ₗ TensorProduct.mk k U.V V.V u₀
  let gV := rhs (g₁ ⊗ₜ[k] g₂) ∘ₗ TensorProduct.mk k U.V V.V u₀
  suffices hV : fV = gV from LinearMap.congr_fun hV v
  refine barSum_embed_ext (M := Q₂.right e.2) (L := P₂.left c.2)
    fun d₂ q₂ z₂ hq₂ qq₂ hz₂ qz₂ hq₂_mem hz₂_mem => ?_
  let v₀ := barTailEmbed (Q₂.right e.2) (P₂.left c.2) d₂ q₂ z₂
  have hu₀_mem : u₀ ∈ U.deg (hq₁ + hz₁) (qq₁ + qz₁) :=
    (barTailEmbedHom (Q₁.right e.1) (P₁.left c.1) d₁).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hq₁_mem hz₁_mem rfl rfl)
  have hg₂q₂ : (Q₂.left d₂).actL e.2 f.2 g₂ q₂ ∈ (Q₂.obj d₂ f.2).deg (hg₂ + hq₂) (qg₂ + qq₂) :=
    (Q₂.left d₂).actL_mem e.2 f.2 hg₂_mem hq₂_mem rfl rfl
  change (barShuffleInternal (Q₁.right f.1) (Q₂.right f.2) (P₁.left c.1) (P₂.left c.2)).f
      ((boxtimesActHom ((P₁.tensor Q₁).left c.1) ((P₂.tensor Q₂).left c.2) e f).f
        ((g₁ ⊗ₜ[k] g₂) ⊗ₜ[k] (u₀ ⊗ₜ[k] v₀))) =
    (P₁.boxtimes P₂).barActL (Q₁.boxtimes Q₂) c e f (g₁ ⊗ₜ[k] g₂)
      ((barShuffleInternal (Q₁.right e.1) (Q₂.right e.2) (P₁.left c.1) (P₂.left c.2)).f
        (u₀ ⊗ₜ[k] v₀))
  rw [boxtimesActHom_tmul ((P₁.tensor Q₁).left c.1) ((P₂.tensor Q₂).left c.2) e f g₁ v₀
      hg₂_mem hu₀_mem, map_zsmul]
  have h1 : (((P₁.tensor Q₁).left c.1).act e.1 f.1).f (g₁ ⊗ₜ[k] u₀) =
      barTailEmbed (Q₁.right f.1) (P₁.left c.1) d₁ ((Q₁.left d₁).actL e.1 f.1 g₁ q₁) z₁ :=
    (BarReassociate.tensor_actL P₁ Q₁ c.1 e.1 f.1 g₁ u₀).trans
      (barActL_embed P₁ Q₁ c.1 e.1 f.1 d₁ g₁ q₁ z₁)
  have h2 : (((P₂.tensor Q₂).left c.2).act e.2 f.2).f (g₂ ⊗ₜ[k] v₀) =
      barTailEmbed (Q₂.right f.2) (P₂.left c.2) d₂ ((Q₂.left d₂).actL e.2 f.2 g₂ q₂) z₂ :=
    (BarReassociate.tensor_actL P₂ Q₂ c.2 e.2 f.2 g₂ v₀).trans
      (barActL_embed P₂ Q₂ c.2 e.2 f.2 d₂ g₂ q₂ z₂)
  rw [h1, h2,
    barShuffleInternal_embed (Q₁.right f.1) (Q₂.right f.2) (P₁.left c.1) (P₂.left c.2)
      d₁ d₂ _ z₂ hz₁_mem hg₂q₂,
    barShuffleInternal_embed (Q₁.right e.1) (Q₂.right e.2) (P₁.left c.1) (P₂.left c.2)
      d₁ d₂ _ z₂ hz₁_mem hq₂_mem,
    map_zsmul]
  erw [barActL_embed (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) c e f (d₁, d₂)]
  have h3 : ((Q₁.boxtimes Q₂).left (d₁, d₂)).actL e f (g₁ ⊗ₜ[k] g₂) (q₁ ⊗ₜ[k] q₂) =
      (Int.negOnePow (hg₂ * hq₁) : ℤ) •
        ((Q₁.left d₁).actL e.1 f.1 g₁ q₁ ⊗ₜ[k] (Q₂.left d₂).actL e.2 f.2 g₂ q₂) :=
    boxtimesActHom_tmul (Q₁.left d₁) (Q₂.left d₂) e f g₁ q₂ hg₂_mem hq₁_mem
  rw [h3, map_zsmul, LinearMap.smul_apply, smul_smul, smul_smul, ← Units.val_mul,
    ← Int.negOnePow_add, ← Units.val_mul, ← Int.negOnePow_add]
  exact congrArg (· • _) (BarShuffle.negOnePow_congr_even'
    (hg₂ * (hq₁ + hz₁) + hz₁ * (hg₂ + hq₂)) (hz₁ * hq₂ + hg₂ * hq₁) (hg₂ * hz₁) (by ring))

/-- `barTensorShuffle` commutes strictly with the residual right `(C₁ ⊗ C₂)` action in every
bidegree and bar length. -/
theorem barTensorShuffle_natural_right {C₁ D₁ E₁ C₂ D₂ E₂ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁) (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂)
    (a b : (C₁.tensor C₂).Obj) (e : (E₁.tensor E₂).Obj)
    (x : (((P₁.tensor Q₁).boxtimes (P₂.tensor Q₂)).obj b e).V)
    (f : ((C₁.tensor C₂).Hom a b).V) :
    (barTensorShuffle (Q₁.right e.1) (Q₂.right e.2) (P₁.left a.1) (P₂.left a.2)).f
        ((((P₁.tensor Q₁).boxtimes (P₂.tensor Q₂)).right e).act a b |>.f (x ⊗ₜ[k] f)) =
      ((((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).right e).act a b).f
        ((barTensorShuffle (Q₁.right e.1) (Q₂.right e.2) (P₁.left b.1) (P₂.left b.2)).f x ⊗ₜ[k]
          f) := by
  let U := barTensor (Q₁.right e.1) (P₁.left b.1)
  let V := barTensor (Q₂.right e.2) (P₂.left b.2)
  let lhs : ((C₁.Hom a.1 b.1).tensor (C₂.Hom a.2 b.2)).V →ₗ[k] (U.tensor V).V →ₗ[k]
      (barTensor ((Q₁.right e.1).boxtimes (Q₂.right e.2))
        ((P₁.left a.1).boxtimes (P₂.left a.2))).V :=
    (LinearMap.compr₂ (TensorProduct.mk k _ _)
      ((barTensorShuffle (Q₁.right e.1) (Q₂.right e.2) (P₁.left a.1) (P₂.left a.2)).f ∘ₗ
        (((P₁.tensor Q₁).boxtimes (P₂.tensor Q₂)).right e |>.act a b).f)).flip
  let rhs : ((C₁.Hom a.1 b.1).tensor (C₂.Hom a.2 b.2)).V →ₗ[k] (U.tensor V).V →ₗ[k]
      (barTensor ((Q₁.right e.1).boxtimes (Q₂.right e.2))
        ((P₁.left a.1).boxtimes (P₂.left a.2))).V :=
    (LinearMap.compr₂ (TensorProduct.mk k _ _)
      (((((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).right e).act a b).f ∘ₗ
        TensorProduct.map
          (barTensorShuffle (Q₁.right e.1) (Q₂.right e.2) (P₁.left b.1) (P₂.left b.2)).f
          LinearMap.id)).flip
  suffices h : lhs = rhs from LinearMap.congr_fun (LinearMap.congr_fun h f) x
  refine GComplex.tensor_hom_ext (C₁.Hom a.1 b.1) (C₂.Hom a.2 b.2)
    fun hf₁ qf₁ hf₂ qf₂ f₁ f₂ hf₁_mem hf₂_mem => ?_
  refine TensorProduct.ext' fun u v => ?_
  let fU := lhs (f₁ ⊗ₜ[k] f₂) ∘ₗ (TensorProduct.mk k U.V V.V).flip v
  let gU := rhs (f₁ ⊗ₜ[k] f₂) ∘ₗ (TensorProduct.mk k U.V V.V).flip v
  suffices hU : fU = gU from LinearMap.congr_fun hU u
  refine barSum_embed_ext (M := Q₁.right e.1) (L := P₁.left b.1)
    fun d₁ q₁ z₁ hq₁ qq₁ hz₁ qz₁ hq₁_mem hz₁_mem => ?_
  let u₀ := barTailEmbed (Q₁.right e.1) (P₁.left b.1) d₁ q₁ z₁
  let fV := lhs (f₁ ⊗ₜ[k] f₂) ∘ₗ TensorProduct.mk k U.V V.V u₀
  let gV := rhs (f₁ ⊗ₜ[k] f₂) ∘ₗ TensorProduct.mk k U.V V.V u₀
  suffices hV : fV = gV from LinearMap.congr_fun hV v
  refine barSum_embed_ext (M := Q₂.right e.2) (L := P₂.left b.2)
    fun d₂ q₂ z₂ hq₂ qq₂ hz₂ qz₂ hq₂_mem hz₂_mem => ?_
  let v₀ := barTailEmbed (Q₂.right e.2) (P₂.left b.2) d₂ q₂ z₂
  have hv₀_mem : v₀ ∈ V.deg (hq₂ + hz₂) (qq₂ + qz₂) :=
    (barTailEmbedHom (Q₂.right e.2) (P₂.left b.2) d₂).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hq₂_mem hz₂_mem rfl rfl)
  have hz₁f₁ : actTail P₁ a.1 b.1 f₁ d₁ z₁ ∈
      (barTailInternal (P₁.left a.1) d₁).deg (hz₁ + hf₁) (qz₁ + qf₁) :=
    actTail_mem P₁ a.1 b.1 d₁ hf₁_mem hz₁_mem
  change (barShuffleInternal (Q₁.right e.1) (Q₂.right e.2) (P₁.left a.1) (P₂.left a.2)).f
      ((boxtimesRightActHom ((P₁.tensor Q₁).right e.1) ((P₂.tensor Q₂).right e.2) a b).f
        ((u₀ ⊗ₜ[k] v₀) ⊗ₜ[k] (f₁ ⊗ₜ[k] f₂))) =
    (P₁.boxtimes P₂).barActR ((Q₁.boxtimes Q₂).right e) a b
      ((barShuffleInternal (Q₁.right e.1) (Q₂.right e.2) (P₁.left b.1) (P₂.left b.2)).f
        (u₀ ⊗ₜ[k] v₀)) (f₁ ⊗ₜ[k] f₂)
  rw [boxtimesRightActHom_tmul ((P₁.tensor Q₁).right e.1) ((P₂.tensor Q₂).right e.2) a b u₀ f₂
      hv₀_mem hf₁_mem, map_zsmul]
  have h1 : (((P₁.tensor Q₁).right e.1).act a.1 b.1).f (u₀ ⊗ₜ[k] f₁) =
      barTailEmbed (Q₁.right e.1) (P₁.left a.1) d₁ q₁ (actTail P₁ a.1 b.1 f₁ d₁ z₁) :=
    (BarReassociate.tensor_actR P₁ Q₁ a.1 b.1 e.1 u₀ f₁).trans
      (barActR_embed P₁ (Q₁.right e.1) a.1 b.1 d₁ q₁ z₁ f₁)
  have h2 : (((P₂.tensor Q₂).right e.2).act a.2 b.2).f (v₀ ⊗ₜ[k] f₂) =
      barTailEmbed (Q₂.right e.2) (P₂.left a.2) d₂ q₂ (actTail P₂ a.2 b.2 f₂ d₂ z₂) :=
    (BarReassociate.tensor_actR P₂ Q₂ a.2 b.2 e.2 v₀ f₂).trans
      (barActR_embed P₂ (Q₂.right e.2) a.2 b.2 d₂ q₂ z₂ f₂)
  rw [h1, h2,
    barShuffleInternal_embed (Q₁.right e.1) (Q₂.right e.2) (P₁.left a.1) (P₂.left a.2)
      d₁ d₂ q₁ _ hz₁f₁ hq₂_mem,
    barShuffleInternal_embed (Q₁.right e.1) (Q₂.right e.2) (P₁.left b.1) (P₂.left b.2)
      d₁ d₂ q₁ z₂ hz₁_mem hq₂_mem,
    map_zsmul, LinearMap.smul_apply]
  erw [barActR_embed (P₁.boxtimes P₂) ((Q₁.boxtimes Q₂).right e) a b (d₁, d₂),
    actTail_ezTotal P₁ P₂ a.1 b.1 a.2 b.2 d₁ d₂ hf₁_mem hf₂_mem hz₁_mem hz₂_mem]
  rw [map_zsmul, smul_smul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    ← Units.val_mul, ← Int.negOnePow_add]
  exact congrArg (· • _) (BarShuffle.negOnePow_congr_even'
    ((hq₂ + hz₂) * hf₁ + (hz₁ + hf₁) * hq₂) (hz₁ * hq₂ + hz₂ * hf₁) (hq₂ * hf₁) (by ring))

/-- The strict dg-bimodule monoidal interchange morphism
`(P₁ ⊗ Q₁) ⊠ (P₂ ⊗ Q₂) → (P₁ ⊠ P₂) ⊗ (Q₁ ⊠ Q₂)`,
built objectwise from `barTensorShuffle` with both exterior naturality laws in every degree. -/
def bimoduleTensorShuffleHom {C₁ D₁ E₁ C₂ D₂ E₂ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁)
    (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂) :
    Bimodule.Hom ((P₁.tensor Q₁).boxtimes (P₂.tensor Q₂))
      ((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)) where
  app c e := barTensorShuffle (Q₁.right e.1) (Q₂.right e.2) (P₁.left c.1) (P₂.left c.2)
  natural_right a b e x f := barTensorShuffle_natural_right P₁ Q₁ P₂ Q₂ a b e x f
  natural_left c e f g x := barTensorShuffle_natural_left P₁ Q₁ P₂ Q₂ c e f g x

private def asIdRestrictLeft {C : DGCat k} {L L' : C.LeftModule} (φ : L.Hom L') :
    L.Hom ((DGFunctor.id C).restrictLeft L') where
  app := φ.app
  natural := φ.natural

private def asIdRestrictRight {C : DGCat k} {M M' : C.RightModule} (ψ : M.Hom M') :
    M.Hom ((DGFunctor.id C).restrictRight M') where
  app := ψ.app
  natural := ψ.natural

private theorem pushBarTensor_id_eq_tensorMap {C D E : DGCat k}
    {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q')
    (c : C.Obj) (e : E.Obj) (w : (tensorObj P Q c e).V) :
    ((DGFunctor.id D).pushBarTensor
      (asIdRestrictRight (ψ.right e)) (asIdRestrictLeft (φ.left c))).f w =
      ((φ.tensor ψ).app c e).f w := by
  let fM : (tensorObj P Q c e).V →ₗ[k] (tensorObj P' Q' c e).V :=
    ((DGFunctor.id D).pushBarTensor
      (asIdRestrictRight (ψ.right e)) (asIdRestrictLeft (φ.left c))).f
  let gM : (tensorObj P Q c e).V →ₗ[k] (tensorObj P' Q' c e).V :=
    ((φ.tensor ψ).app c e).f
  suffices hm : fM = gM from LinearMap.congr_fun hm w
  refine tensorWord_ext fun s d q p => ?_
  change ((DGFunctor.id D).pushBarTensor
      (asIdRestrictRight (ψ.right e)) (asIdRestrictLeft (φ.left c))).f
      (barLayerIncl (Q.right e) (P.left c) s
        (layerGen (Q.right e) (barT (P.left c) s) d q p)) =
    ((φ.tensor ψ).app c e).f (tensorWord P Q c e s d q p)
  rw [DGFunctor.pushBarTensor_incl, DGFunctor.pushBarLayer_gen, Bimodule.Hom.tensor_word]
  refine congrArg (tensorWord P' Q' c e s d ((ψ.app d e).f q)) ?_
  clear q
  induction s generalizing d with
  | zero => rfl
  | succ s ih =>
    refine LinearMap.congr_fun (barStep_ext fun d' a t => ?_) p
    refine (DGFunctor.pushBarT_gen (DGFunctor.id D) (asIdRestrictLeft (φ.left c))
      s d d' a t).trans ?_
    change barGen D (barT (P'.left c) s) d d' a
        (((DGFunctor.id D).pushBarT (asIdRestrictLeft (φ.left c)) s d').f t) =
      mapStep false (mapT false (L := P.left c) (L' := P'.left c)
        (fun x => (φ.app c x).f) s) d (barGen D (barT (P.left c) s) d d' a t)
    rw [mapStep_gen, spar_false, ih d' t]

/-- Strict naturality of `bimoduleTensorShuffleHom` in all four bimodule morphisms as an
equality of `Bimodule.Hom`s. -/
theorem bimoduleTensorShuffleHom_natural {C₁ D₁ E₁ C₂ D₂ E₂ : DGCat k}
    {P₁ P₁' : Bimodule C₁ D₁} {Q₁ Q₁' : Bimodule D₁ E₁}
    {P₂ P₂' : Bimodule C₂ D₂} {Q₂ Q₂' : Bimodule D₂ E₂}
    (φ₁ : Bimodule.Hom P₁ P₁') (ψ₁ : Bimodule.Hom Q₁ Q₁')
    (φ₂ : Bimodule.Hom P₂ P₂') (ψ₂ : Bimodule.Hom Q₂ Q₂') :
    (bimoduleTensorShuffleHom P₁' Q₁' P₂' Q₂').comp
        (bimoduleHomBoxtimes (φ₁.tensor ψ₁) (φ₂.tensor ψ₂)) =
      ((bimoduleHomBoxtimes φ₁ φ₂).tensor (bimoduleHomBoxtimes ψ₁ ψ₂)).comp
        (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂) := by
  refine Bimodule.Hom.ext fun c e z => ?_
  rcases c with ⟨c₁, c₂⟩
  rcases e with ⟨e₁, e₂⟩
  let lhs := ((bimoduleTensorShuffleHom P₁' Q₁' P₂' Q₂').comp
    (bimoduleHomBoxtimes (φ₁.tensor ψ₁) (φ₂.tensor ψ₂))).app (c₁, c₂) (e₁, e₂)
  let rhs := (((bimoduleHomBoxtimes φ₁ φ₂).tensor (bimoduleHomBoxtimes ψ₁ ψ₂)).comp
    (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂)).app (c₁, c₂) (e₁, e₂)
  suffices h : lhs.f = rhs.f from LinearMap.congr_fun h z
  refine TensorProduct.ext' fun x y => ?_
  let r₁ := asIdRestrictRight (ψ₁.right e₁)
  let r₂ := asIdRestrictRight (ψ₂.right e₂)
  let l₁ := asIdRestrictLeft (φ₁.left c₁)
  let l₂ := asIdRestrictLeft (φ₂.left c₂)
  have hnat := barTensorShuffle_natural (DGFunctor.id D₁) (DGFunctor.id D₂) r₁ r₂ l₁ l₂ x y
  have hid₁₂ : ∀ w, (((DGFunctor.id D₁).tensor (DGFunctor.id D₂)).pushBarTensor
      (r₁.boxtimes (DGFunctor.id D₁) (DGFunctor.id D₂) r₂)
      (l₁.boxtimes (DGFunctor.id D₁) (DGFunctor.id D₂) l₂)).f w =
      (((bimoduleHomBoxtimes φ₁ φ₂).tensor (bimoduleHomBoxtimes ψ₁ ψ₂)).app (c₁, c₂) (e₁, e₂)).f w
      := fun w => by
    let fM : (tensorObj (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (c₁, c₂) (e₁, e₂)).V →ₗ[k]
        (tensorObj (P₁'.boxtimes P₂') (Q₁'.boxtimes Q₂') (c₁, c₂) (e₁, e₂)).V :=
      (((DGFunctor.id D₁).tensor (DGFunctor.id D₂)).pushBarTensor
        (r₁.boxtimes (DGFunctor.id D₁) (DGFunctor.id D₂) r₂)
        (l₁.boxtimes (DGFunctor.id D₁) (DGFunctor.id D₂) l₂)).f
    let gM : (tensorObj (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (c₁, c₂) (e₁, e₂)).V →ₗ[k]
        (tensorObj (P₁'.boxtimes P₂') (Q₁'.boxtimes Q₂') (c₁, c₂) (e₁, e₂)).V :=
      (((bimoduleHomBoxtimes φ₁ φ₂).tensor (bimoduleHomBoxtimes ψ₁ ψ₂)).app (c₁, c₂) (e₁, e₂)).f
    suffices hm : fM = gM from LinearMap.congr_fun hm w
    refine tensorWord_ext fun s d q p => ?_
    change (((DGFunctor.id D₁).tensor (DGFunctor.id D₂)).pushBarTensor _ _).f
        (barLayerIncl ((Q₁.boxtimes Q₂).right (e₁, e₂)) ((P₁.boxtimes P₂).left (c₁, c₂)) s
          (layerGen ((Q₁.boxtimes Q₂).right (e₁, e₂))
            (barT ((P₁.boxtimes P₂).left (c₁, c₂)) s) d q p)) =
      (((bimoduleHomBoxtimes φ₁ φ₂).tensor (bimoduleHomBoxtimes ψ₁ ψ₂)).app (c₁, c₂) (e₁, e₂)).f
        (tensorWord (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (c₁, c₂) (e₁, e₂) s d q p)
    rw [DGFunctor.pushBarTensor_incl, DGFunctor.pushBarLayer_gen, Bimodule.Hom.tensor_word]
    refine congrArg (tensorWord (P₁'.boxtimes P₂') (Q₁'.boxtimes Q₂') (c₁, c₂) (e₁, e₂) s d _) ?_
    clear q
    induction s generalizing d with
    | zero => rfl
    | succ s ih =>
      refine LinearMap.congr_fun (barStep_ext fun d' a t => ?_) p
      refine (DGFunctor.pushBarT_gen ((DGFunctor.id D₁).tensor (DGFunctor.id D₂))
        (l₁.boxtimes (DGFunctor.id D₁) (DGFunctor.id D₂) l₂) s d d' a t).trans ?_
      let idM : ((D₁.tensor D₂).Hom d' d).V →ₗ[k] ((D₁.tensor D₂).Hom d' d).V :=
        (((DGFunctor.id D₁).tensor (DGFunctor.id D₂)).map d' d).f
      have hidM : idM = LinearMap.id := TensorProduct.ext' fun _ _ => rfl
      have ha : idM a = a := LinearMap.congr_fun hidM a
      change barGen (D₁.tensor D₂) (barT ((P₁'.boxtimes P₂').left (c₁, c₂)) s) d d' (idM a) _ = _
      rw [ha]
      change barGen (D₁.tensor D₂) (barT ((P₁'.boxtimes P₂').left (c₁, c₂)) s) d d' a _ =
        mapStep false (mapT false (L := (P₁.boxtimes P₂).left (c₁, c₂))
          (L' := (P₁'.boxtimes P₂').left (c₁, c₂))
          (fun x => ((bimoduleHomBoxtimes φ₁ φ₂).app (c₁, c₂) x).f) s) d
          (barGen (D₁.tensor D₂) (barT ((P₁.boxtimes P₂).left (c₁, c₂)) s) d d' a t)
      rw [mapStep_gen, spar_false]
      exact congrArg _ (ih d' t)
  change (barTensorShuffle (Q₁'.right e₁) (Q₂'.right e₂) (P₁'.left c₁) (P₂'.left c₂)).f
      (((φ₁.tensor ψ₁).app c₁ e₁).f x ⊗ₜ[k] ((φ₂.tensor ψ₂).app c₂ e₂).f y) =
    (((bimoduleHomBoxtimes φ₁ φ₂).tensor (bimoduleHomBoxtimes ψ₁ ψ₂)).app (c₁, c₂) (e₁, e₂)).f
      ((barTensorShuffle (Q₁.right e₁) (Q₂.right e₂) (P₁.left c₁) (P₂.left c₂)).f
        (x ⊗ₜ[k] y))
  rw [← pushBarTensor_id_eq_tensorMap φ₁ ψ₁ c₁ e₁ x,
    ← pushBarTensor_id_eq_tensorMap φ₂ ψ₂ c₂ e₂ y, ← hnat, hid₁₂]

/-- Action of `bimoduleTensorShuffleHom` on length-zero `barPair ⊗ₜ barPair` cut inputs. -/
theorem bimoduleTensorShuffleHom_pair {C₁ D₁ E₁ C₂ D₂ E₂ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁)
    (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂)
    (c₁ : C₁.Obj) (c₂ : C₂.Obj) (e₁ : E₁.Obj) (e₂ : E₂.Obj) (d₁ : D₁.Obj) (d₂ : D₂.Obj)
    (q₁ : (Q₁.obj d₁ e₁).V) {q₂ : (Q₂.obj d₂ e₂).V}
    {p₁ : (P₁.obj c₁ d₁).V} (p₂ : (P₂.obj c₂ d₂).V)
    {hp₁ qp₁ hq₂ qq₂ : ℤ}
    (hp₁_mem : p₁ ∈ (P₁.obj c₁ d₁).deg hp₁ qp₁) (hq₂_mem : q₂ ∈ (Q₂.obj d₂ e₂).deg hq₂ qq₂) :
    ((bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂).app (c₁, c₂) (e₁, e₂)).f
        ((barPair (Q₁.right e₁) (P₁.left c₁) d₁).f (q₁ ⊗ₜ[k] p₁) ⊗ₜ[k]
          (barPair (Q₂.right e₂) (P₂.left c₂) d₂).f (q₂ ⊗ₜ[k] p₂)) =
      (Int.negOnePow (hp₁ * hq₂) : ℤ) •
        (barPair ((Q₁.boxtimes Q₂).right (e₁, e₂)) ((P₁.boxtimes P₂).left (c₁, c₂)) (d₁, d₂)).f
          ((q₁ ⊗ₜ[k] q₂) ⊗ₜ[k] (p₁ ⊗ₜ[k] p₂)) :=
  barTensorShuffle_pair (Q₁.right e₁) (Q₂.right e₂) (P₁.left c₁) (P₂.left c₂)
    d₁ d₂ q₁ p₂ hp₁_mem hq₂_mem

/-- Compatibility of `bimoduleTensorShuffleHom` with `barTensorSwap` and Koszul braiding. -/
theorem bimoduleTensorShuffleHom_braid {C₁ D₁ E₁ C₂ D₂ E₂ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁)
    (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂)
    (c₁ : C₁.Obj) (c₂ : C₂.Obj) (e₁ : E₁.Obj) (e₂ : E₂.Obj) :
    (barTensorSwap (Q₁.right e₁) (Q₂.right e₂) (P₁.left c₁) (P₂.left c₂)).comp
        ((bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂).app (c₁, c₂) (e₁, e₂)) =
      ((bimoduleTensorShuffleHom P₂ Q₂ P₁ Q₁).app (c₂, c₁) (e₂, e₁)).comp
        (GComplex.koszulHom (tensorObj P₁ Q₁ c₁ e₁) (tensorObj P₂ Q₂ c₂ e₂)) :=
  barTensorShuffle_braid (Q₁.right e₁) (Q₂.right e₂) (P₁.left c₁) (P₂.left c₂)

/-- Compatibility of `bimoduleTensorShuffleHom` with `barTensorAssoc` for three composable
pairs of bimodules. -/
theorem bimoduleTensorShuffleHom_assoc {C₁ D₁ E₁ C₂ D₂ E₂ C₃ D₃ E₃ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁)
    (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂)
    (P₃ : Bimodule C₃ D₃) (Q₃ : Bimodule D₃ E₃)
    (c₁ : C₁.Obj) (c₂ : C₂.Obj) (c₃ : C₃.Obj)
    (e₁ : E₁.Obj) (e₂ : E₂.Obj) (e₃ : E₃.Obj) :
    (barTensorAssoc (Q₁.right e₁) (Q₂.right e₂) (Q₃.right e₃)
        (P₁.left c₁) (P₂.left c₂) (P₃.left c₃)).comp
      ((barTensorShuffle ((Q₁.right e₁).boxtimes (Q₂.right e₂)) (Q₃.right e₃)
          ((P₁.left c₁).boxtimes (P₂.left c₂)) (P₃.left c₃)).comp
        (((bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂).app (c₁, c₂) (e₁, e₂)).tensorMap
          (GComplex.Hom.id (tensorObj P₃ Q₃ c₃ e₃)))) =
      (barTensorShuffle (Q₁.right e₁) ((Q₂.right e₂).boxtimes (Q₃.right e₃))
          (P₁.left c₁) ((P₂.left c₂).boxtimes (P₃.left c₃))).comp
        (((GComplex.Hom.id (tensorObj P₁ Q₁ c₁ e₁)).tensorMap
          ((bimoduleTensorShuffleHom P₂ Q₂ P₃ Q₃).app (c₂, c₃) (e₂, e₃))).comp
          (GComplex.tensorAssoc (tensorObj P₁ Q₁ c₁ e₁) (tensorObj P₂ Q₂ c₂ e₂)
            (tensorObj P₃ Q₃ c₃ e₃))) :=
  barTensorShuffle_assoc_hom (Q₁.right e₁) (Q₂.right e₂) (Q₃.right e₃)
    (P₁.left c₁) (P₂.left c₂) (P₃.left c₃)

/-- Bundled two-sided bar tensor shuffle symmetric monoidal package unifying
`BarTensorShuffle`, `BarTensorShuffleAssoc`, `BarTensorShuffleSymmetry`, and
`BarTensorShuffleUnit`, together with the strict bimodule interchange morphism
`bimoduleTensorShuffleHom`. -/
structure BarTensorShuffleMonoidalPackage {C₁ D₁ E₁ C₂ D₂ E₂ C₃ D₃ E₃ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁)
    (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂)
    (P₃ : Bimodule C₃ D₃) (Q₃ : Bimodule D₃ E₃) where
  /-- Strict bimodule monoidal interchange `(P₁ ⊗ Q₁) ⊠ (P₂ ⊗ Q₂) → (P₁ ⊠ P₂) ⊗ (Q₁ ⊠ Q₂)`. -/
  interchange₁₂ :
    Bimodule.Hom ((P₁.tensor Q₁).boxtimes (P₂.tensor Q₂))
      ((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂))
  /-- Strict associativity of the two-sided shuffle at all external object triples. -/
  assoc_hom : ∀ c₁ c₂ c₃ e₁ e₂ e₃,
    (barTensorAssoc (Q₁.right e₁) (Q₂.right e₂) (Q₃.right e₃)
        (P₁.left c₁) (P₂.left c₂) (P₃.left c₃)).comp
      ((barTensorShuffle ((Q₁.right e₁).boxtimes (Q₂.right e₂)) (Q₃.right e₃)
          ((P₁.left c₁).boxtimes (P₂.left c₂)) (P₃.left c₃)).comp
        ((interchange₁₂.app (c₁, c₂) (e₁, e₂)).tensorMap
          (GComplex.Hom.id (tensorObj P₃ Q₃ c₃ e₃)))) =
      (barTensorShuffle (Q₁.right e₁) ((Q₂.right e₂).boxtimes (Q₃.right e₃))
          (P₁.left c₁) ((P₂.left c₂).boxtimes (P₃.left c₃))).comp
        (((GComplex.Hom.id (tensorObj P₁ Q₁ c₁ e₁)).tensorMap
          ((bimoduleTensorShuffleHom P₂ Q₂ P₃ Q₃).app (c₂, c₃) (e₂, e₃))).comp
          (GComplex.tensorAssoc (tensorObj P₁ Q₁ c₁ e₁) (tensorObj P₂ Q₂ c₂ e₂)
            (tensorObj P₃ Q₃ c₃ e₃)))
  /-- Strict Koszul braiding law at all external object pairs. -/
  braid_hom : ∀ c₁ c₂ e₁ e₂,
    (barTensorSwap (Q₁.right e₁) (Q₂.right e₂) (P₁.left c₁) (P₂.left c₂)).comp
        (interchange₁₂.app (c₁, c₂) (e₁, e₂)) =
      ((bimoduleTensorShuffleHom P₂ Q₂ P₁ Q₁).app (c₂, c₁) (e₂, e₁)).comp
        (GComplex.koszulHom (tensorObj P₁ Q₁ c₁ e₁) (tensorObj P₂ Q₂ c₂ e₂))
  /-- Involution of `barTensorSwap` at all external object pairs. -/
  swap_cancel : ∀ c₁ c₂ e₁ e₂,
    (barTensorSwap (Q₂.right e₂) (Q₁.right e₁) (P₂.left c₂) (P₁.left c₁)).comp
        (barTensorSwap (Q₁.right e₁) (Q₂.right e₂) (P₁.left c₁) (P₂.left c₂)) =
      GComplex.Hom.id (barTensor ((Q₁.right e₁).boxtimes (Q₂.right e₂))
        ((P₁.left c₁).boxtimes (P₂.left c₂)))
  /-- Cohomology equivalence induced by `barTensorAssoc`. -/
  assocHEquiv : ∀ c₁ c₂ c₃ e₁ e₂ e₃,
    (barTensor (((Q₁.right e₁).boxtimes (Q₂.right e₂)).boxtimes (Q₃.right e₃))
      (((P₁.left c₁).boxtimes (P₂.left c₂)).boxtimes (P₃.left c₃))).H ≃ₗ[k]
    (barTensor ((Q₁.right e₁).boxtimes ((Q₂.right e₂).boxtimes (Q₃.right e₃)))
      ((P₁.left c₁).boxtimes ((P₂.left c₂).boxtimes (P₃.left c₃)))).H
  /-- Cohomology equivalence induced by `barTensorSwap`. -/
  swapHEquiv : ∀ c₁ c₂ e₁ e₂,
    (barTensor ((Q₁.right e₁).boxtimes (Q₂.right e₂))
      ((P₁.left c₁).boxtimes (P₂.left c₂))).H ≃ₗ[k]
    (barTensor ((Q₂.right e₂).boxtimes (Q₁.right e₁))
      ((P₂.left c₂).boxtimes (P₁.left c₁))).H

namespace BarTensorShuffleMonoidalPackage

/-- Canonical two-sided bar tensor shuffle symmetric monoidal package for three composable
pairs of bimodules. -/
def ofTriples {C₁ D₁ E₁ C₂ D₂ E₂ C₃ D₃ E₃ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁)
    (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂)
    (P₃ : Bimodule C₃ D₃) (Q₃ : Bimodule D₃ E₃) :
    BarTensorShuffleMonoidalPackage P₁ Q₁ P₂ Q₂ P₃ Q₃ where
  interchange₁₂ := bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂
  assoc_hom := bimoduleTensorShuffleHom_assoc P₁ Q₁ P₂ Q₂ P₃ Q₃
  braid_hom := bimoduleTensorShuffleHom_braid P₁ Q₁ P₂ Q₂
  swap_cancel c₁ c₂ e₁ e₂ :=
    barTensorSwap_cancel (Q₁.right e₁) (Q₂.right e₂) (P₁.left c₁) (P₂.left c₂)
  assocHEquiv c₁ c₂ c₃ e₁ e₂ e₃ :=
    hEquivOfQuasiIso
      (barTensorAssoc (Q₁.right e₁) (Q₂.right e₂) (Q₃.right e₃)
        (P₁.left c₁) (P₂.left c₂) (P₃.left c₃))
      (barTensorAssoc_quasiIso (Q₁.right e₁) (Q₂.right e₂) (Q₃.right e₃)
        (P₁.left c₁) (P₂.left c₂) (P₃.left c₃))
  swapHEquiv c₁ c₂ e₁ e₂ :=
    hEquivOfQuasiIso
      (barTensorSwap (Q₁.right e₁) (Q₂.right e₂) (P₁.left c₁) (P₂.left c₂))
      (barTensorSwap_quasiIso (Q₁.right e₁) (Q₂.right e₂) (P₁.left c₁) (P₂.left c₂))

end BarTensorShuffleMonoidalPackage

end BarTensorShuffleMonoidal

/-! ## 5. Master Bar Shuffle & Reassociation Coherence Assembly -/

section MasterAssembly

variable {k : Type} [CommRing k]

/-! ### 5a. Tail-insertion calculus and the strict interchange–associator hexagon -/

/-- Lift a family of linear maps `φ : ∀ e', L(e') → L'(e')` across every bar-tail length. -/
def mapTailMap {E : DGCat k} {L L' : E.LeftModule}
    (φ : ∀ e', (L.obj e').V →ₗ[k] (L'.obj e').V) (e : E.Obj) :
    (barTailInternal L e).V →ₗ[k] (barTailInternal L' e).V :=
  DirectSum.toModule k ℕ _ fun s =>
    barTailIncl L' e s ∘ₗ mapT false (L := L) (L' := L') φ s e

theorem mapTailMap_incl {E : DGCat k} {L L' : E.LeftModule}
    (φ : ∀ e', (L.obj e').V →ₗ[k] (L'.obj e').V) (e : E.Obj) (s : ℕ) (w : (barT L s e).V) :
    mapTailMap φ e (barTailIncl L e s w) =
      barTailIncl L' e s (mapT false (L := L) (L' := L') φ s e w) := by
  have hx := lof_dec_irrel (k := k) (N := fun i => (barT L i e).V)
    (fun i j => Classical.propDecidable (i = j)) instDecidableEqNat s w
  rw [show barTailIncl L e s w = DirectSum.lof k ℕ (fun i => (barT L i e).V) s w from hx]
  exact DirectSum.toModule_lof _ _ _

theorem mapTailMap_prepend {E : DGCat k} {L L' : E.LeftModule}
    (φ : ∀ e', (L.obj e').V →ₗ[k] (L'.obj e').V) (e e' : E.Obj)
    (g : (E.Hom e' e).V) (w : (barTailInternal L e').V) :
    mapTailMap φ e (tailPrepend L e e' g w) =
      tailPrepend L' e e' g (mapTailMap φ e' w) := by
  suffices h : mapTailMap φ e ∘ₗ tailPrepend L e e' g =
      tailPrepend L' e e' g ∘ₗ mapTailMap φ e' from LinearMap.congr_fun h w
  refine GComplex.sum_ext (A := fun s => barT L s e') fun s y => ?_
  change mapTailMap φ e (tailPrepend L e e' g (barTailIncl L e' s y)) =
    tailPrepend L' e e' g (mapTailMap φ e' (barTailIncl L e' s y))
  rw [tailPrepend_incl, mapTailMap_incl, mapTailMap_incl, tailPrepend_incl]
  change barTailIncl L' e (s + 1)
      (mapStep false (mapT false (L := L) (L' := L') φ s) e
        (barGen E (barT L s) e e' g y)) = _
  rw [mapStep_gen, spar_false]

theorem mapTailMap_mem {E : DGCat k} {L L' : E.LeftModule}
    (φ : ∀ e', (L.obj e').V →ₗ[k] (L'.obj e').V) (n r : ℤ)
    (hφ : ∀ e' h q x, x ∈ (L.obj e').deg h q → φ e' x ∈ (L'.obj e').deg (h + n) (q + r))
    (e : E.Obj) {w : (barTailInternal L e).V} {hw qw : ℤ}
    (hw_mem : w ∈ (barTailInternal L e).deg hw qw) :
    mapTailMap φ e w ∈ (barTailInternal L' e).deg (hw + n) (qw + r) := by
  refine (GComplex.sum_deg_le (A := fun s => barT L s e)
    (S := ((barTailInternal L' e).deg (hw + n) (qw + r)).comap (mapTailMap φ e))
    fun s y hy => ?_) hw_mem
  change mapTailMap φ e (barTailIncl L e s y) ∈ (barTailInternal L' e).deg (hw + n) (qw + r)
  rw [mapTailMap_incl]
  refine GComplex.sumIncl_mem (fun i => barT L' i e) s ?_
  have hb := mapT_bideg false n r (L := L) (L' := L') φ
    (fun e' h q x hx => by
      simpa only [add_comm n h, add_comm r q] using hφ e' h q x hx) s e hw qw y hy
  simpa only [add_comm n hw, add_comm r qw] using hb

/-- `mapTailMap` is additive in the family of endpoint maps. -/
theorem mapTailMap_add {E : DGCat k} {L L' : E.LeftModule}
    (φ ψ : ∀ e', (L.obj e').V →ₗ[k] (L'.obj e').V) (e : E.Obj) (w : (barTailInternal L e).V) :
    mapTailMap (L := L) (L' := L') (fun e' => φ e' + ψ e') e w =
      mapTailMap (L := L) (L' := L') φ e w + mapTailMap (L := L) (L' := L') ψ e w := by
  let lhs := mapTailMap (L := L) (L' := L') (fun e' => φ e' + ψ e') e
  let rhs := mapTailMap (L := L) (L' := L') φ e + mapTailMap (L := L) (L' := L') ψ e
  suffices h : lhs = rhs from LinearMap.congr_fun h w
  refine GComplex.sum_ext (A := fun s => barT L s e) fun s q => ?_
  change mapTailMap (fun e' => φ e' + ψ e') e (barTailIncl L e s q) =
    mapTailMap φ e (barTailIncl L e s q) + mapTailMap ψ e (barTailIncl L e s q)
  rw [mapTailMap_incl, mapTailMap_incl, mapTailMap_incl, ← map_add]
  refine congrArg (barTailIncl L' e s) ?_
  clear lhs rhs w
  induction s generalizing e with
  | zero => rfl
  | succ s ih =>
    let fS := mapT false (L := L) (L' := L') (fun e' => φ e' + ψ e') (s + 1) e
    let gS := mapT false (L := L) (L' := L') φ (s + 1) e +
      mapT false (L := L) (L' := L') ψ (s + 1) e
    suffices hS : fS = gS from LinearMap.congr_fun hS q
    refine barStep_ext fun e' g q' => ?_
    change mapStep false _ e (barGen E (barT L s) e e' g q') =
      mapStep false _ e (barGen E (barT L s) e e' g q') +
        mapStep false _ e (barGen E (barT L s) e e' g q')
    rw [mapStep_gen, mapStep_gen, mapStep_gen, spar_false, ih e' q', map_add]

/-- `mapTailMap` is scalar-linear in the family of endpoint maps. -/
theorem mapTailMap_smul {E : DGCat k} {L L' : E.LeftModule}
    (a : k) (φ : ∀ e', (L.obj e').V →ₗ[k] (L'.obj e').V) (e : E.Obj)
    (w : (barTailInternal L e).V) :
    mapTailMap (L := L) (L' := L') (fun e' => a • φ e') e w =
      a • mapTailMap (L := L) (L' := L') φ e w := by
  let lhs := mapTailMap (L := L) (L' := L') (fun e' => a • φ e') e
  let rhs := a • mapTailMap (L := L) (L' := L') φ e
  suffices h : lhs = rhs from LinearMap.congr_fun h w
  refine GComplex.sum_ext (A := fun s => barT L s e) fun s q => ?_
  change mapTailMap (fun e' => a • φ e') e (barTailIncl L e s q) =
    a • mapTailMap φ e (barTailIncl L e s q)
  rw [mapTailMap_incl, mapTailMap_incl, ← map_smul]
  refine congrArg (barTailIncl L' e s) ?_
  clear lhs rhs w
  induction s generalizing e with
  | zero => rfl
  | succ s ih =>
    let fS := mapT false (L := L) (L' := L') (fun e' => a • φ e') (s + 1) e
    let gS := a • mapT false (L := L) (L' := L') φ (s + 1) e
    suffices hS : fS = gS from LinearMap.congr_fun hS q
    refine barStep_ext fun e' g q' => ?_
    change mapStep false _ e (barGen E (barT L s) e e' g q') =
      a • mapStep false _ e (barGen E (barT L s) e e' g q')
    rw [mapStep_gen, mapStep_gen, spar_false, ih e' q', map_smul]

/-- All-length insertion family `q ↦ barTailEmbed q z` generalizing `BarReassociate.assocInsert`.
-/
def assocInsertTotal {C D E : DGCat k} (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (d : D.Obj) (z : (barTailInternal (P.left c) d).V) :
    ∀ e', (Q.obj d e').V →ₗ[k] (tensorObj P Q c e').V :=
  fun e' => (barTailEmbed (Q.right e') (P.left c) d).flip z

/-- Lift `assocInsertTotal P Q c d z` across an entire exterior `Q`-tail. -/
def mapTailInsert {C D E : DGCat k} (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (d : D.Obj) (z : (barTailInternal (P.left c) d).V) (e : E.Obj) :
    (barTailInternal (Q.left d) e).V →ₗ[k] (barTailInternal ((P.tensor Q).left c) e).V :=
  mapTailMap (L := Q.left d) (L' := (P.tensor Q).left c) (assocInsertTotal P Q c d z) e

theorem mapTailInsert_prepend {C D E : DGCat k} (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (d : D.Obj) (z : (barTailInternal (P.left c) d).V)
    (e e' : E.Obj) (g : (E.Hom e' e).V) (w : (barTailInternal (Q.left d) e').V) :
    mapTailInsert P Q c d z e (tailPrepend (Q.left d) e e' g w) =
      tailPrepend ((P.tensor Q).left c) e e' g (mapTailInsert P Q c d z e' w) :=
  mapTailMap_prepend (L := Q.left d) (L' := (P.tensor Q).left c)
    (assocInsertTotal P Q c d z) e e' g w

theorem mapTailInsert_mem {C D E : DGCat k} (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (d : D.Obj) {z : (barTailInternal (P.left c) d).V}
    (e : E.Obj) {w : (barTailInternal (Q.left d) e).V} {hz qz hw qw : ℤ}
    (hz_mem : z ∈ (barTailInternal (P.left c) d).deg hz qz)
    (hw_mem : w ∈ (barTailInternal (Q.left d) e).deg hw qw) :
    mapTailInsert P Q c d z e w ∈
      (barTailInternal ((P.tensor Q).left c) e).deg (hw + hz) (qw + qz) :=
  mapTailMap_mem (L := Q.left d) (L' := (P.tensor Q).left c)
    (assocInsertTotal P Q c d z) hz qz
    (fun e' h q x hx =>
      show barTailEmbed (Q.right e') (P.left c) d x z ∈
          (barSum (Q.right e') (P.left c)).deg (h + hz) (q + qz) from
        (barTailEmbedHom (Q.right e') (P.left c) d).deg_le _ _
          (GComplex.tmul_mem_tensorDeg _ _ hx hz_mem rfl rfl)) e hw_mem

/-- Bilinear wrapper for `mapTailInsert` in its inserted tail `z` and exterior tail `w`. -/
def mapTailInsertBilin {C D E : DGCat k} (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (d : D.Obj) (e : E.Obj) :
    (barTailInternal (P.left c) d).V →ₗ[k] (barTailInternal (Q.left d) e).V →ₗ[k]
      (barTailInternal ((P.tensor Q).left c) e).V where
  toFun z := mapTailInsert P Q c d z e
  map_add' z₁ z₂ := LinearMap.ext fun w => by
    have hfun : assocInsertTotal P Q c d (z₁ + z₂) =
        fun e' => assocInsertTotal P Q c d z₁ e' + assocInsertTotal P Q c d z₂ e' := by
      funext e'; ext q; exact map_add (barTailEmbed (Q.right e') (P.left c) d q) z₁ z₂
    rw [LinearMap.add_apply, mapTailInsert, mapTailInsert, mapTailInsert, hfun]
    exact mapTailMap_add (L := Q.left d) (L' := (P.tensor Q).left c)
      (assocInsertTotal P Q c d z₁) (assocInsertTotal P Q c d z₂) e w
  map_smul' a z := LinearMap.ext fun w => by
    have hfun : assocInsertTotal P Q c d (a • z) =
        fun e' => a • assocInsertTotal P Q c d z e' := by
      funext e'; ext q; exact map_smul (barTailEmbed (Q.right e') (P.left c) d q) a z
    rw [RingHom.id_apply, LinearMap.smul_apply, mapTailInsert, mapTailInsert, hfun]
    exact mapTailMap_smul (L := Q.left d) (L' := (P.tensor Q).left c)
      a (assocInsertTotal P Q c d z) e w

/-- Action of `associatorInvHom` on arbitrary all-length embedded generators. -/
theorem associatorInv_embed {C D E F : DGCat k}
    (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (d : D.Obj) (e : E.Obj)
    (r : (R.obj e f).V) (w : (barTailInternal (Q.left d) e).V)
    (z : (barTailInternal (P.left c) d).V) :
    ((associatorInvHom P Q R).app c f).f
        (barTailEmbed ((Q.tensor R).right f) (P.left c) d
          (barTailEmbed (R.right f) (Q.left d) e r w) z) =
      barTailEmbed (R.right f) ((P.tensor Q).left c) e r (mapTailInsert P Q c d z e w) := by
  let lhs : (barTailInternal (P.left c) d).V →ₗ[k] (tensorObj (P.tensor Q) R c f).V :=
    ((associatorInvHom P Q R).app c f).f ∘ₗ
      barTailEmbed ((Q.tensor R).right f) (P.left c) d
        (barTailEmbed (R.right f) (Q.left d) e r w)
  let rhs : (barTailInternal (P.left c) d).V →ₗ[k] (tensorObj (P.tensor Q) R c f).V :=
    barTailEmbed (R.right f) ((P.tensor Q).left c) e r ∘ₗ
      (mapTailInsertBilin P Q c d e).flip w
  suffices heq : lhs = rhs from LinearMap.congr_fun heq z
  refine GComplex.sum_ext (A := fun t => barT (P.left c) t d) fun t p => ?_
  let lW : (barTailInternal (Q.left d) e).V →ₗ[k] (tensorObj (P.tensor Q) R c f).V :=
    ((associatorInvHom P Q R).app c f).f ∘ₗ
      (barTailEmbed ((Q.tensor R).right f) (P.left c) d).flip (barTailIncl (P.left c) d t p) ∘ₗ
      barTailEmbed (R.right f) (Q.left d) e r
  let rW : (barTailInternal (Q.left d) e).V →ₗ[k] (tensorObj (P.tensor Q) R c f).V :=
    barTailEmbed (R.right f) ((P.tensor Q).left c) e r ∘ₗ
      mapTailInsert P Q c d (barTailIncl (P.left c) d t p) e
  suffices hw : lW = rW from LinearMap.congr_fun hw w
  refine GComplex.sum_ext (A := fun s => barT (Q.left d) s e) fun s q => ?_
  change ((associatorInvHom P Q R).app c f).f
      (barTailEmbed ((Q.tensor R).right f) (P.left c) d
        (barTailEmbed (R.right f) (Q.left d) e r (barTailIncl (Q.left d) e s q))
        (barTailIncl (P.left c) d t p)) =
    barTailEmbed (R.right f) ((P.tensor Q).left c) e r
      (mapTailInsert P Q c d (barTailIncl (P.left c) d t p) e (barTailIncl (Q.left d) e s q))
  rw [barTailEmbed_incl, barTailEmbed_incl, mapTailInsert, mapTailMap_incl, barTailEmbed_incl,
    ← barLayerIncl_eq, ← barLayerIncl_eq, ← barLayerIncl_eq]
  refine (associatorInv_word P Q R c f t d s e r q p).trans ?_
  refine congrArg (tensorWord (P.tensor Q) R c f s e r) ?_
  have heqIns : ∀ (s' : ℕ) (e' : E.Obj) (q' : (barT (Q.left d) s' e').V),
      mapT false (L := Q.left d) (L' := (P.tensor Q).left c)
          (BarReassociate.assocInsert P Q c t d p) s' e' q' =
        mapT false (L := Q.left d) (L' := (P.tensor Q).left c)
          (assocInsertTotal P Q c d (barTailIncl (P.left c) d t p)) s' e' q' := by
    intro s'
    induction s' with
    | zero =>
      intro e' q'
      change barLayerIncl (Q.right e') (P.left c) t
          (layerGen (Q.right e') (barT (P.left c) t) d q' p) =
        barTailEmbed (Q.right e') (P.left c) d q' (barTailIncl (P.left c) d t p)
      rw [barTailEmbed_incl, barLayerIncl_eq]
    | succ s' ih =>
      intro e' q'
      exact mapStep_congr false ih e' q'
  exact heqIns s e q

/-- Action of right-whiskering `φ ⊗ id_R` on an embedded generator. -/
theorem rightWhisker_embed {C D E : DGCat k} {P P' : Bimodule C D}
    (φ : Bimodule.Hom P P') (R : Bimodule D E)
    (c : C.Obj) (e : E.Obj) (d : D.Obj)
    (r : (R.obj d e).V) (w : (barTailInternal (P.left c) d).V) :
    ((rightWhisker φ R).app c e).f (barTailEmbed (R.right e) (P.left c) d r w) =
      barTailEmbed (R.right e) (P'.left c) d r
        (mapTailMap (L := P.left c) (L' := P'.left c) (fun d' => (φ.app c d').f) d w) := by
  suffices h : ((rightWhisker φ R).app c e).f ∘ₗ barTailEmbed (R.right e) (P.left c) d r =
      barTailEmbed (R.right e) (P'.left c) d r ∘ₗ
        mapTailMap (L := P.left c) (L' := P'.left c) (fun d' => (φ.app c d').f) d from
    LinearMap.congr_fun h w
  refine GComplex.sum_ext (A := fun s => barT (P.left c) s d) fun s q => ?_
  change ((rightWhisker φ R).app c e).f
      (barTailEmbed (R.right e) (P.left c) d r (barTailIncl (P.left c) d s q)) =
    barTailEmbed (R.right e) (P'.left c) d r
      (mapTailMap (L := P.left c) (L' := P'.left c) (fun d' => (φ.app c d').f) d
        (barTailIncl (P.left c) d s q))
  rw [barTailEmbed_incl, mapTailMap_incl, barTailEmbed_incl, ← barLayerIncl_eq, ← barLayerIncl_eq]
  exact Bimodule.Hom.tensor_word φ (Bimodule.Hom.id R) c e s d r q

/-- Action of left-whiskering `id_P ⊗ ψ` on an embedded generator. -/
theorem leftWhisker_embed {C D E : DGCat k} (P : Bimodule C D) {Q Q' : Bimodule D E}
    (ψ : Bimodule.Hom Q Q') (c : C.Obj) (e : E.Obj) (d : D.Obj)
    (q : (Q.obj d e).V) (z : (barTailInternal (P.left c) d).V) :
    ((leftWhisker P ψ).app c e).f (barTailEmbed (Q.right e) (P.left c) d q z) =
      barTailEmbed (Q'.right e) (P.left c) d ((ψ.app d e).f q) z := by
  suffices h : ((leftWhisker P ψ).app c e).f ∘ₗ barTailEmbed (Q.right e) (P.left c) d q =
      barTailEmbed (Q'.right e) (P.left c) d ((ψ.app d e).f q) from LinearMap.congr_fun h z
  refine GComplex.sum_ext (A := fun t => barT (P.left c) t d) fun t p => ?_
  change ((leftWhisker P ψ).app c e).f
      (barTailEmbed (Q.right e) (P.left c) d q (barTailIncl (P.left c) d t p)) =
    barTailEmbed (Q'.right e) (P.left c) d ((ψ.app d e).f q) (barTailIncl (P.left c) d t p)
  rw [barTailEmbed_incl, barTailEmbed_incl, ← barLayerIncl_eq, ← barLayerIncl_eq]
  refine (Bimodule.Hom.tensor_word (Bimodule.Hom.id P) ψ c e t d q p).trans ?_
  refine congrArg (tensorWord P Q' c e t d ((ψ.app d e).f q)) ?_
  exact mapT_id (L := P.left c) t d p

set_option maxHeartbeats 1600000 in
-- The length induction checks all three shuffle branches on homogeneous bar-tail generators.
/-- Core tail-interchange identity for the strict bimodule interchange–associator hexagon. -/
private theorem shuffleTail_mapTailInsert_incl
    {C₁ D₁ E₁ C₂ D₂ E₂ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁)
    (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂)
    (c₁ : C₁.Obj) (c₂ : C₂.Obj) (d₁ : D₁.Obj) (d₂ : D₂.Obj)
    {z₁ : (barTailInternal (P₁.left c₁) d₁).V} {z₂ : (barTailInternal (P₂.left c₂) d₂).V}
    {hz₁ qz₁ hz₂ qz₂ : ℤ}
    (hz₁_mem : z₁ ∈ (barTailInternal (P₁.left c₁) d₁).deg hz₁ qz₁)
    (hz₂_mem : z₂ ∈ (barTailInternal (P₂.left c₂) d₂).deg hz₂ qz₂) :
    ∀ (n : ℕ) {s₁ s₂ : ℕ}, s₁ + s₂ = n → ∀ (e₁ : E₁.Obj) (e₂ : E₂.Obj)
      {hw₁ qw₁ hw₂ qw₂ : ℤ}
      {w₁ : (barT (Q₁.left d₁) s₁ e₁).V} {w₂ : (barT (Q₂.left d₂) s₂ e₂).V},
      w₁ ∈ (barT (Q₁.left d₁) s₁ e₁).deg hw₁ qw₁ →
      w₂ ∈ (barT (Q₂.left d₂) s₂ e₂).deg hw₂ qw₂ →
      mapTailMap (L := ((P₁.tensor Q₁).left c₁).boxtimes ((P₂.tensor Q₂).left c₂))
          (L' := ((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).left (c₁, c₂))
          (fun e' => ((bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂).app (c₁, c₂) e').f) (e₁, e₂)
          (ezTotal ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂
            (mapTailInsert P₁ Q₁ c₁ d₁ z₁ e₁ (barTailIncl (Q₁.left d₁) e₁ s₁ w₁))
            (mapTailInsert P₂ Q₂ c₂ d₂ z₂ e₂ (barTailIncl (Q₂.left d₂) e₂ s₂ w₂))) =
        (Int.negOnePow (hz₁ * hw₂) : ℤ) •
          mapTailInsert (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (c₁, c₂) (d₁, d₂)
            (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂) (e₁, e₂)
            (ezTotal (Q₁.left d₁) (Q₂.left d₂) e₁ e₂
              (barTailIncl (Q₁.left d₁) e₁ s₁ w₁) (barTailIncl (Q₂.left d₂) e₂ s₂ w₂))
  | n, s₁, s₂, hn, e₁, e₂, hw₁, qw₁, hw₂, qw₂, w₁, w₂, hw₁_mem, hw₂_mem => by
    let Φ := mapTailMap (L := ((P₁.tensor Q₁).left c₁).boxtimes ((P₂.tensor Q₂).left c₂))
      (L' := ((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).left (c₁, c₂))
      (fun e' => ((bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂).app (c₁, c₂) e').f) (e₁, e₂)
    let Ψ := mapTailInsert (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (c₁, c₂) (d₁, d₂)
      (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂) (e₁, e₂)
    let u₀ := barTailIncl (Q₁.left d₁) e₁ s₁ w₁
    let v₀ := barTailIncl (Q₂.left d₂) e₂ s₂ w₂
    let u₁ := mapTailInsert P₁ Q₁ c₁ d₁ z₁ e₁ u₀
    let v₁ := mapTailInsert P₂ Q₂ c₂ d₂ z₂ e₂ v₀
    let ε : ℤ := Int.negOnePow (hz₁ * hw₂)
    have h₀ : Φ (ezZeroPart ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂ u₁ v₁) =
        ε • Ψ (ezZeroPart (Q₁.left d₁) (Q₂.left d₂) e₁ e₂ u₀ v₀) := by
      dsimp only [u₀, v₀, u₁, v₁, mapTailInsert]
      rw [mapTailMap_incl, mapTailMap_incl, ezZeroPart_incl, ezZeroPart_incl]
      cases s₁ <;> cases s₂
      · dsimp only [Φ, Ψ, mapTailInsert]
        rw [mapTailMap_incl]
        have hΨ0 := mapTailMap_incl (L := (Q₁.boxtimes Q₂).left (d₁, d₂))
          (L' := ((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).left (c₁, c₂))
          (assocInsertTotal (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (c₁, c₂) (d₁, d₂)
            (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂)) (e₁, e₂) 0 (w₁ ⊗ₜ[k] w₂)
        refine Eq.trans ?_ (congrArg (ε • ·) hΨ0.symm)
        change barTailIncl (((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).left (c₁, c₂)) (e₁, e₂) 0
            ((barShuffleInternal (Q₁.right e₁) (Q₂.right e₂) (P₁.left c₁) (P₂.left c₂)).f
              (barTailEmbed (Q₁.right e₁) (P₁.left c₁) d₁ w₁ z₁ ⊗ₜ[k]
                barTailEmbed (Q₂.right e₂) (P₂.left c₂) d₂ w₂ z₂)) =
          ε • barTailIncl (((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).left (c₁, c₂)) (e₁, e₂) 0
            (barTailEmbed ((Q₁.boxtimes Q₂).right (e₁, e₂)) ((P₁.boxtimes P₂).left (c₁, c₂))
              (d₁, d₂) (w₁ ⊗ₜ[k] w₂) (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂))
        rw [barShuffleInternal_embed (Q₁.right e₁) (Q₂.right e₂) (P₁.left c₁) (P₂.left c₂)
          d₁ d₂ w₁ z₂ hz₁_mem hw₂_mem, map_zsmul]
        rfl
      all_goals rw [map_zero, map_zero, smul_zero]
    have hL : Φ (ezLeftPart ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂ u₁ v₁) =
        ε • Ψ (ezLeftPart (Q₁.left d₁) (Q₂.left d₂) e₁ e₂ u₀ v₀) := by
      rcases s₁ with _ | s₁
      · dsimp only [u₀, u₁, mapTailInsert]
        rw [mapTailMap_incl, ezLeftPart_incl_zero, ezLeftPart_incl_zero,
          map_zero, map_zero, smul_zero]
      · let fM := Φ ∘ₗ (ezLeftPart ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂).flip v₁
          ∘ₗ mapTailInsert P₁ Q₁ c₁ d₁ z₁ e₁ ∘ₗ barTailIncl (Q₁.left d₁) e₁ (s₁ + 1)
        let gM := (ε : k) • (Ψ ∘ₗ (ezLeftPart (Q₁.left d₁) (Q₂.left d₂) e₁ e₂).flip v₀ ∘ₗ
          barTailIncl (Q₁.left d₁) e₁ (s₁ + 1))
        suffices h : w₁ ∈ LinearMap.eqLocus fM gM from h.trans (Int.cast_smul_eq_zsmul k _ _)
        refine (barStep_deg_le (S := LinearMap.eqLocus fM gM)
          fun e₁' hg qg g' w₁' _ hw₁'_mem => ?_) hw₁_mem
        change Φ (ezLeftPart ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂
            (mapTailInsert P₁ Q₁ c₁ d₁ z₁ e₁
              (barTailIncl (Q₁.left d₁) e₁ (s₁ + 1)
                (barGen E₁ (barT (Q₁.left d₁) s₁) e₁ e₁' g' w₁'))) v₁) =
          (ε : k) • Ψ (ezLeftPart (Q₁.left d₁) (Q₂.left d₂) e₁ e₂
            (barTailIncl (Q₁.left d₁) e₁ (s₁ + 1)
              (barGen E₁ (barT (Q₁.left d₁) s₁) e₁ e₁' g' w₁')) v₀)
        have hΨp := mapTailInsert_prepend (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (c₁, c₂) (d₁, d₂)
          (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂) (e₁, e₂) (e₁', e₂)
          (g' ⊗ₜ[k] E₂.id e₂)
          (ezTotal (Q₁.left d₁) (Q₂.left d₂) e₁' e₂ (barTailIncl (Q₁.left d₁) e₁' s₁ w₁') v₀)
        dsimp only [Φ, Ψ, v₀, v₁]
        rw [Int.cast_smul_eq_zsmul, ← tailPrepend_incl, mapTailInsert_prepend,
          ezLeftPart_prepend, ezLeftPart_prepend, mapTailMap_prepend]
        refine Eq.trans ?_ (congrArg (ε • ·) hΨp.symm)
        rw [shuffleTail_mapTailInsert_incl P₁ Q₁ P₂ Q₂ c₁ c₂ d₁ d₂ hz₁_mem hz₂_mem
          (s₁ + s₂) rfl e₁' e₂ hw₁'_mem hw₂_mem, map_zsmul]
    have hR : Φ (ezRightPart ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂ u₁ v₁) =
        ε • Ψ (ezRightPart (Q₁.left d₁) (Q₂.left d₂) e₁ e₂ u₀ v₀) := by
      rcases s₂ with _ | s₂
      · dsimp only [v₀, v₁, mapTailInsert]
        rw [mapTailMap_incl, ezRightPart_incl_zero, ezRightPart_incl_zero,
          map_zero, map_zero, smul_zero]
      · let fM := Φ ∘ₗ ezRightPart ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂ u₁
          ∘ₗ mapTailInsert P₂ Q₂ c₂ d₂ z₂ e₂ ∘ₗ barTailIncl (Q₂.left d₂) e₂ (s₂ + 1)
        let gM := (ε : k) • (Ψ ∘ₗ ezRightPart (Q₁.left d₁) (Q₂.left d₂) e₁ e₂ u₀ ∘ₗ
          barTailIncl (Q₂.left d₂) e₂ (s₂ + 1))
        suffices h : w₂ ∈ LinearMap.eqLocus fM gM from h.trans (Int.cast_smul_eq_zsmul k _ _)
        refine (barStep_deg_le (S := LinearMap.eqLocus fM gM)
          fun e₂' hh qh h' w₂' hh_mem hw₂'_mem => ?_) hw₂_mem
        change Φ (ezRightPart ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂ u₁
            (mapTailInsert P₂ Q₂ c₂ d₂ z₂ e₂
              (barTailIncl (Q₂.left d₂) e₂ (s₂ + 1)
                (barGen E₂ (barT (Q₂.left d₂) s₂) e₂ e₂' h' w₂')))) =
          (ε : k) • Ψ (ezRightPart (Q₁.left d₁) (Q₂.left d₂) e₁ e₂ u₀
            (barTailIncl (Q₂.left d₂) e₂ (s₂ + 1)
              (barGen E₂ (barT (Q₂.left d₂) s₂) e₂ e₂' h' w₂')))
        have hu₀_mem := GComplex.sumIncl_mem (fun i => barT (Q₁.left d₁) i e₁) s₁ hw₁_mem
        have hu₁_mem := mapTailInsert_mem P₁ Q₁ c₁ d₁ e₁ hz₁_mem hu₀_mem
        have hΨp := mapTailInsert_prepend (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (c₁, c₂) (d₁, d₂)
          (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂) (e₁, e₂) (e₁, e₂')
          (E₁.id e₁ ⊗ₜ[k] h')
          (ezTotal (Q₁.left d₁) (Q₂.left d₂) e₁ e₂' u₀ (barTailIncl (Q₂.left d₂) e₂' s₂ w₂'))
        dsimp only [Φ, Ψ, u₀, u₁]
        rw [Int.cast_smul_eq_zsmul, ← tailPrepend_incl, mapTailInsert_prepend,
          ezRightPart_prepend ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂)
            e₁ e₂ e₂' _ hu₁_mem hh_mem,
          ezRightPart_prepend (Q₁.left d₁) (Q₂.left d₂) e₁ e₂ e₂' _ hu₀_mem hh_mem,
          map_zsmul, map_zsmul, mapTailMap_prepend]
        refine Eq.trans ?_ (congrArg (ε • (Int.negOnePow (hw₁ * (hh + 1 - 1)) : ℤ) • ·) hΨp.symm)
        rw [shuffleTail_mapTailInsert_incl P₁ Q₁ P₂ Q₂ c₁ c₂ d₁ d₂ hz₁_mem hz₂_mem
          (s₁ + s₂) rfl e₁ e₂' hw₁_mem hw₂'_mem, map_zsmul, smul_smul, smul_smul,
          ← Units.val_mul, ← Int.negOnePow_add, ← Units.val_mul, ← Int.negOnePow_add]
        dsimp only [ε]
        have hexp : (hw₁ + hz₁) * (hh + 1 - 1) + hz₁ * (hw₂ - hh) =
            hz₁ * hw₂ + hw₁ * (hh + 1 - 1) := by ring
        rw [hexp]
    change Φ (ezTotal ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂ u₁ v₁) =
      ε • Ψ (ezTotal (Q₁.left d₁) (Q₂.left d₂) e₁ e₂ u₀ v₀)
    rw [ezTotal_apply_parts ((P₁.tensor Q₁).left c₁), map_add, map_add, h₀, hL, hR,
      ezTotal_apply_parts (Q₁.left d₁), map_add, map_add, smul_add, smul_add]
termination_by n _ _ _ _ _ _ _ _ _ _ _ _ _ => n
decreasing_by all_goals omega

/-- All-length version of `shuffleTail_mapTailInsert_incl`. -/
theorem shuffleTail_mapTailInsert
    {C₁ D₁ E₁ C₂ D₂ E₂ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁)
    (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂)
    (c₁ : C₁.Obj) (c₂ : C₂.Obj) (d₁ : D₁.Obj) (d₂ : D₂.Obj) (e₁ : E₁.Obj) (e₂ : E₂.Obj)
    {z₁ : (barTailInternal (P₁.left c₁) d₁).V} {z₂ : (barTailInternal (P₂.left c₂) d₂).V}
    {w₁ : (barTailInternal (Q₁.left d₁) e₁).V} {w₂ : (barTailInternal (Q₂.left d₂) e₂).V}
    {hz₁ qz₁ hz₂ qz₂ hw₁ qw₁ hw₂ qw₂ : ℤ}
    (hz₁_mem : z₁ ∈ (barTailInternal (P₁.left c₁) d₁).deg hz₁ qz₁)
    (hz₂_mem : z₂ ∈ (barTailInternal (P₂.left c₂) d₂).deg hz₂ qz₂)
    (hw₁_mem : w₁ ∈ (barTailInternal (Q₁.left d₁) e₁).deg hw₁ qw₁)
    (hw₂_mem : w₂ ∈ (barTailInternal (Q₂.left d₂) e₂).deg hw₂ qw₂) :
    mapTailMap (L := ((P₁.tensor Q₁).left c₁).boxtimes ((P₂.tensor Q₂).left c₂))
        (L' := ((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).left (c₁, c₂))
        (fun e' => ((bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂).app (c₁, c₂) e').f) (e₁, e₂)
        (ezTotal ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂
          (mapTailInsert P₁ Q₁ c₁ d₁ z₁ e₁ w₁) (mapTailInsert P₂ Q₂ c₂ d₂ z₂ e₂ w₂)) =
      (Int.negOnePow (hz₁ * hw₂) : ℤ) •
        mapTailInsert (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (c₁, c₂) (d₁, d₂)
          (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂) (e₁, e₂)
          (ezTotal (Q₁.left d₁) (Q₂.left d₂) e₁ e₂ w₁ w₂) := by
  let Φ := mapTailMap (L := ((P₁.tensor Q₁).left c₁).boxtimes ((P₂.tensor Q₂).left c₂))
    (L' := ((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).left (c₁, c₂))
    (fun e' => ((bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂).app (c₁, c₂) e').f) (e₁, e₂)
  let Ψ := mapTailInsert (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (c₁, c₂) (d₁, d₂)
    (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂) (e₁, e₂)
  let ε : ℤ := Int.negOnePow (hz₁ * hw₂)
  let fM := Φ ∘ₗ (ezTotal ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂).flip
    (mapTailInsert P₂ Q₂ c₂ d₂ z₂ e₂ w₂) ∘ₗ mapTailInsert P₁ Q₁ c₁ d₁ z₁ e₁
  let gM := (ε : k) • (Ψ ∘ₗ (ezTotal (Q₁.left d₁) (Q₂.left d₂) e₁ e₂).flip w₂)
  suffices h : w₁ ∈ LinearMap.eqLocus fM gM from h.trans (Int.cast_smul_eq_zsmul k _ _)
  refine (GComplex.sum_deg_le (A := fun s₁ => barT (Q₁.left d₁) s₁ e₁)
    (S := LinearMap.eqLocus fM gM) fun s₁ w₁' hw₁' => ?_) hw₁_mem
  let u₀ := barTailIncl (Q₁.left d₁) e₁ s₁ w₁'
  let f' := Φ ∘ₗ ezTotal ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂
    (mapTailInsert P₁ Q₁ c₁ d₁ z₁ e₁ u₀) ∘ₗ mapTailInsert P₂ Q₂ c₂ d₂ z₂ e₂
  let g' := (ε : k) • (Ψ ∘ₗ ezTotal (Q₁.left d₁) (Q₂.left d₂) e₁ e₂ u₀)
  change w₂ ∈ LinearMap.eqLocus f' g'
  refine (GComplex.sum_deg_le (A := fun s₂ => barT (Q₂.left d₂) s₂ e₂)
    (S := LinearMap.eqLocus f' g') fun s₂ w₂' hw₂' => ?_) hw₂_mem
  exact (shuffleTail_mapTailInsert_incl P₁ Q₁ P₂ Q₂ c₁ c₂ d₁ d₂ hz₁_mem hz₂_mem
    (s₁ + s₂) rfl e₁ e₂ hw₁' hw₂').trans (Int.cast_smul_eq_zsmul k _ _).symm

set_option maxHeartbeats 1600000 in
-- Checking the hexagon involves four nested `barSum_embed_ext` reductions on homogeneous factors.
/-- **Master Coherence Theorem #1 (Strict Bimodule Interchange–Associator Hexagon, inverse):**
Over any commutative ring `k`, the strict monoidal interchange `bimoduleTensorShuffleHom`
commutes on the nose with the inverse bar associator `associatorInvHom` as an equality of
`Bimodule.Hom`s. -/
theorem bimoduleTensorShuffleHom_associatorInv
    {C₁ D₁ E₁ F₁ C₂ D₂ E₂ F₂ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁) (R₁ : Bimodule E₁ F₁)
    (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂) (R₂ : Bimodule E₂ F₂) :
    (rightWhisker (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂) (R₁.boxtimes R₂)).comp
      ((bimoduleTensorShuffleHom (P₁.tensor Q₁) R₁ (P₂.tensor Q₂) R₂).comp
        (bimoduleHomBoxtimes (associatorInvHom P₁ Q₁ R₁) (associatorInvHom P₂ Q₂ R₂))) =
    (associatorInvHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).comp
      ((leftWhisker (P₁.boxtimes P₂) (bimoduleTensorShuffleHom Q₁ R₁ Q₂ R₂)).comp
        (bimoduleTensorShuffleHom P₁ (Q₁.tensor R₁) P₂ (Q₂.tensor R₂))) := by
  refine Bimodule.Hom.ext fun c f x => ?_
  rcases c with ⟨c₁, c₂⟩
  rcases f with ⟨f₁, f₂⟩
  let U := tensorObj P₁ (Q₁.tensor R₁) c₁ f₁
  let V := tensorObj P₂ (Q₂.tensor R₂) c₂ f₂
  let L := ((rightWhisker (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂) (R₁.boxtimes R₂)).comp
      ((bimoduleTensorShuffleHom (P₁.tensor Q₁) R₁ (P₂.tensor Q₂) R₂).comp
        (bimoduleHomBoxtimes (associatorInvHom P₁ Q₁ R₁) (associatorInvHom P₂ Q₂ R₂)))).app
      (c₁, c₂) (f₁, f₂)
  let R := ((associatorInvHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).comp
      ((leftWhisker (P₁.boxtimes P₂) (bimoduleTensorShuffleHom Q₁ R₁ Q₂ R₂)).comp
        (bimoduleTensorShuffleHom P₁ (Q₁.tensor R₁) P₂ (Q₂.tensor R₂)))).app
      (c₁, c₂) (f₁, f₂)
  suffices h : L.f = R.f from LinearMap.congr_fun h x
  refine TensorProduct.ext' fun u v => ?_
  let fU := L.f ∘ₗ (TensorProduct.mk k U.V V.V).flip v
  let gU := R.f ∘ₗ (TensorProduct.mk k U.V V.V).flip v
  suffices hU : fU = gU from LinearMap.congr_fun hU u
  refine barSum_embed_ext (M := (Q₁.tensor R₁).right f₁) (L := P₁.left c₁)
    fun d₁ y₁ z₁ hy₁ qy₁ hz₁ qz₁ hy₁_mem hz₁_mem => ?_
  let fY₁ := fU ∘ₗ (barTailEmbed ((Q₁.tensor R₁).right f₁) (P₁.left c₁) d₁).flip z₁
  let gY₁ := gU ∘ₗ (barTailEmbed ((Q₁.tensor R₁).right f₁) (P₁.left c₁) d₁).flip z₁
  suffices hY₁ : fY₁ = gY₁ from LinearMap.congr_fun hY₁ y₁
  refine barSum_embed_ext (M := R₁.right f₁) (L := Q₁.left d₁)
    fun e₁ r₁ w₁ hr₁ qr₁ hw₁ qw₁ hr₁_mem hw₁_mem => ?_
  let u₀ := barTailEmbed ((Q₁.tensor R₁).right f₁) (P₁.left c₁) d₁
    (barTailEmbed (R₁.right f₁) (Q₁.left d₁) e₁ r₁ w₁) z₁
  let fV := L.f ∘ₗ TensorProduct.mk k U.V V.V u₀
  let gV := R.f ∘ₗ TensorProduct.mk k U.V V.V u₀
  suffices hV : fV = gV from LinearMap.congr_fun hV v
  refine barSum_embed_ext (M := (Q₂.tensor R₂).right f₂) (L := P₂.left c₂)
    fun d₂ y₂ z₂ hy₂ qy₂ hz₂ qz₂ hy₂_mem hz₂_mem => ?_
  let fY₂ := fV ∘ₗ (barTailEmbed ((Q₂.tensor R₂).right f₂) (P₂.left c₂) d₂).flip z₂
  let gY₂ := gV ∘ₗ (barTailEmbed ((Q₂.tensor R₂).right f₂) (P₂.left c₂) d₂).flip z₂
  suffices hY₂ : fY₂ = gY₂ from LinearMap.congr_fun hY₂ y₂
  refine barSum_embed_ext (M := R₂.right f₂) (L := Q₂.left d₂)
    fun e₂ r₂ w₂ hr₂ qr₂ hw₂ qw₂ hr₂_mem hw₂_mem => ?_
  have hY₂_mem : barTailEmbed (R₂.right f₂) (Q₂.left d₂) e₂ r₂ w₂ ∈
      ((Q₂.tensor R₂).right f₂ |>.obj d₂).deg (hr₂ + hw₂) (qr₂ + qw₂) :=
    show barTailEmbed (R₂.right f₂) (Q₂.left d₂) e₂ r₂ w₂ ∈
        (barSum (R₂.right f₂) (Q₂.left d₂)).deg (hr₂ + hw₂) (qr₂ + qw₂) from
      (barTailEmbedHom (R₂.right f₂) (Q₂.left d₂) e₂).deg_le _ _
        (GComplex.tmul_mem_tensorDeg _ _ hr₂_mem hw₂_mem rfl rfl)
  have hW₁Z₁ : mapTailInsert P₁ Q₁ c₁ d₁ z₁ e₁ w₁ ∈
      (barTailInternal ((P₁.tensor Q₁).left c₁) e₁).deg (hw₁ + hz₁) (qw₁ + qz₁) :=
    mapTailInsert_mem P₁ Q₁ c₁ d₁ e₁ hz₁_mem hw₁_mem
  have hRW := rightWhisker_embed (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂) (R₁.boxtimes R₂)
    (c₁, c₂) (f₁, f₂) (e₁, e₂) (r₁ ⊗ₜ[k] r₂)
    (ezTotal ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂
      (mapTailInsert P₁ Q₁ c₁ d₁ z₁ e₁ w₁) (mapTailInsert P₂ Q₂ c₂ d₂ z₂ e₂ w₂))
  have hSh := shuffleTail_mapTailInsert P₁ Q₁ P₂ Q₂ c₁ c₂ d₁ d₂ e₁ e₂
    hz₁_mem hz₂_mem hw₁_mem hw₂_mem
  have hLW := leftWhisker_embed (P₁.boxtimes P₂) (bimoduleTensorShuffleHom Q₁ R₁ Q₂ R₂)
    (c₁, c₂) (f₁, f₂) (d₁, d₂)
    (barTailEmbed (R₁.right f₁) (Q₁.left d₁) e₁ r₁ w₁ ⊗ₜ[k]
      barTailEmbed (R₂.right f₂) (Q₂.left d₂) e₂ r₂ w₂)
    (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂)
  have hAI := associatorInv_embed (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)
    (c₁, c₂) (f₁, f₂) (d₁, d₂) (e₁, e₂) (r₁ ⊗ₜ[k] r₂)
    (ezTotal (Q₁.left d₁) (Q₂.left d₂) e₁ e₂ w₁ w₂)
    (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂)
  change ((rightWhisker (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂) (R₁.boxtimes R₂)).app
        (c₁, c₂) (f₁, f₂)).f
      ((barShuffleInternal (R₁.right f₁) (R₂.right f₂)
          ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂)).f
        (((associatorInvHom P₁ Q₁ R₁).app c₁ f₁).f u₀ ⊗ₜ[k]
          ((associatorInvHom P₂ Q₂ R₂).app c₂ f₂).f
            (barTailEmbed ((Q₂.tensor R₂).right f₂) (P₂.left c₂) d₂
              (barTailEmbed (R₂.right f₂) (Q₂.left d₂) e₂ r₂ w₂) z₂))) =
    ((associatorInvHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).app (c₁, c₂) (f₁, f₂)).f
      (((leftWhisker (P₁.boxtimes P₂) (bimoduleTensorShuffleHom Q₁ R₁ Q₂ R₂)).app
          (c₁, c₂) (f₁, f₂)).f
        ((barShuffleInternal ((Q₁.tensor R₁).right f₁) ((Q₂.tensor R₂).right f₂)
            (P₁.left c₁) (P₂.left c₂)).f
          (u₀ ⊗ₜ[k] barTailEmbed ((Q₂.tensor R₂).right f₂) (P₂.left c₂) d₂
            (barTailEmbed (R₂.right f₂) (Q₂.left d₂) e₂ r₂ w₂) z₂)))
  dsimp only [u₀]
  rw [associatorInv_embed P₁ Q₁ R₁, associatorInv_embed P₂ Q₂ R₂,
    barShuffleInternal_embed (R₁.right f₁) (R₂.right f₂) ((P₁.tensor Q₁).left c₁)
      ((P₂.tensor Q₂).left c₂) e₁ e₂ r₁ _ hW₁Z₁ hr₂_mem,
    map_zsmul,
    barShuffleInternal_embed ((Q₁.tensor R₁).right f₁) ((Q₂.tensor R₂).right f₂)
      (P₁.left c₁) (P₂.left c₂) d₁ d₂ _ z₂ hz₁_mem hY₂_mem,
    map_zsmul, map_zsmul]
  have hLHS :
      ((rightWhisker (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂) (R₁.boxtimes R₂)).app
          (c₁, c₂) (f₁, f₂)).f
        (barTailEmbed ((R₁.right f₁).boxtimes (R₂.right f₂))
          (((P₁.tensor Q₁).left c₁).boxtimes ((P₂.tensor Q₂).left c₂)) (e₁, e₂) (r₁ ⊗ₜ[k] r₂)
          (ezTotal ((P₁.tensor Q₁).left c₁) ((P₂.tensor Q₂).left c₂) e₁ e₂
            (mapTailInsert P₁ Q₁ c₁ d₁ z₁ e₁ w₁) (mapTailInsert P₂ Q₂ c₂ d₂ z₂ e₂ w₂))) =
      (Int.negOnePow (hz₁ * hw₂) : ℤ) •
        barTailEmbed ((R₁.boxtimes R₂).right (f₁, f₂))
          (((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).left (c₁, c₂)) (e₁, e₂) (r₁ ⊗ₜ[k] r₂)
          (mapTailInsert (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (c₁, c₂) (d₁, d₂)
            (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂) (e₁, e₂)
            (ezTotal (Q₁.left d₁) (Q₂.left d₂) e₁ e₂ w₁ w₂)) := by
    refine hRW.trans ?_
    exact (congrArg
      (barTailEmbed ((R₁.boxtimes R₂).right (f₁, f₂))
        (((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).left (c₁, c₂)) (e₁, e₂) (r₁ ⊗ₜ[k] r₂))
      hSh).trans (map_zsmul _ _ _)
  have hRHS :
      ((associatorInvHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).app
          (c₁, c₂) (f₁, f₂)).f
        (((leftWhisker (P₁.boxtimes P₂) (bimoduleTensorShuffleHom Q₁ R₁ Q₂ R₂)).app
            (c₁, c₂) (f₁, f₂)).f
          (barTailEmbed (((Q₁.tensor R₁).right f₁).boxtimes ((Q₂.tensor R₂).right f₂))
            ((P₁.left c₁).boxtimes (P₂.left c₂)) (d₁, d₂)
            (barTailEmbed (R₁.right f₁) (Q₁.left d₁) e₁ r₁ w₁ ⊗ₜ[k]
              barTailEmbed (R₂.right f₂) (Q₂.left d₂) e₂ r₂ w₂)
            (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂))) =
      (Int.negOnePow (hw₁ * hr₂) : ℤ) •
        barTailEmbed ((R₁.boxtimes R₂).right (f₁, f₂))
          (((P₁.boxtimes P₂).tensor (Q₁.boxtimes Q₂)).left (c₁, c₂)) (e₁, e₂) (r₁ ⊗ₜ[k] r₂)
          (mapTailInsert (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (c₁, c₂) (d₁, d₂)
            (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂) (e₁, e₂)
            (ezTotal (Q₁.left d₁) (Q₂.left d₂) e₁ e₂ w₁ w₂)) := by
    refine (congrArg (((associatorInvHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂)
      (R₁.boxtimes R₂)).app (c₁, c₂) (f₁, f₂)).f) hLW).trans ?_
    change ((associatorInvHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).app
        (c₁, c₂) (f₁, f₂)).f
      (barTailEmbed (((Q₁.boxtimes Q₂).tensor (R₁.boxtimes R₂)).right (f₁, f₂))
        ((P₁.boxtimes P₂).left (c₁, c₂)) (d₁, d₂)
        ((barShuffleInternal (R₁.right f₁) (R₂.right f₂) (Q₁.left d₁) (Q₂.left d₂)).f
          (barTailEmbed (R₁.right f₁) (Q₁.left d₁) e₁ r₁ w₁ ⊗ₜ[k]
            barTailEmbed (R₂.right f₂) (Q₂.left d₂) e₂ r₂ w₂))
        (ezTotal (P₁.left c₁) (P₂.left c₂) d₁ d₂ z₁ z₂)) = _
    rw [barShuffleInternal_embed (R₁.right f₁) (R₂.right f₂) (Q₁.left d₁) (Q₂.left d₂)
      e₁ e₂ r₁ w₂ hw₁_mem hr₂_mem, map_zsmul, LinearMap.smul_apply, map_zsmul]
    exact congrArg ((Int.negOnePow (hw₁ * hr₂) : ℤ) • ·) hAI
  rw [hLHS, hRHS, smul_smul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    ← Units.val_mul, ← Int.negOnePow_add]
  have hexp : (hw₁ + hz₁) * hr₂ + hz₁ * hw₂ = hz₁ * (hr₂ + hw₂) + hw₁ * hr₂ := by ring
  rw [hexp]

/-- **Master Coherence Theorem #2 (Strict Bimodule Interchange–Associator Hexagon, forward):**
Over any commutative ring `k`, the forward bar associator `associatorHom` commutes strictly
with `bimoduleTensorShuffleHom` as an equality of `Bimodule.Hom`s. -/
theorem bimoduleTensorShuffleHom_associator
    {C₁ D₁ E₁ F₁ C₂ D₂ E₂ F₂ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁) (R₁ : Bimodule E₁ F₁)
    (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂) (R₂ : Bimodule E₂ F₂) :
    (associatorHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).comp
      ((rightWhisker (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂) (R₁.boxtimes R₂)).comp
        (bimoduleTensorShuffleHom (P₁.tensor Q₁) R₁ (P₂.tensor Q₂) R₂)) =
    ((leftWhisker (P₁.boxtimes P₂) (bimoduleTensorShuffleHom Q₁ R₁ Q₂ R₂)).comp
      (bimoduleTensorShuffleHom P₁ (Q₁.tensor R₁) P₂ (Q₂.tensor R₂))).comp
        (bimoduleHomBoxtimes (associatorHom P₁ Q₁ R₁) (associatorHom P₂ Q₂ R₂)) := by
  have hinv := bimoduleTensorShuffleHom_associatorInv P₁ Q₁ R₁ P₂ Q₂ R₂
  have hbox_id :
      (bimoduleHomBoxtimes (associatorInvHom P₁ Q₁ R₁) (associatorInvHom P₂ Q₂ R₂)).comp
        (bimoduleHomBoxtimes (associatorHom P₁ Q₁ R₁) (associatorHom P₂ Q₂ R₂)) =
      Bimodule.Hom.id (((P₁.tensor Q₁).tensor R₁).boxtimes ((P₂.tensor Q₂).tensor R₂)) := by
    rw [bimoduleHomBoxtimes_comp, associatorInvHom_inv, associatorInvHom_inv,
      bimoduleHomBoxtimes_id]
  calc
    (associatorHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).comp
        ((rightWhisker (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂) (R₁.boxtimes R₂)).comp
          (bimoduleTensorShuffleHom (P₁.tensor Q₁) R₁ (P₂.tensor Q₂) R₂))
      = ((associatorHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).comp
          ((rightWhisker (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂) (R₁.boxtimes R₂)).comp
            ((bimoduleTensorShuffleHom (P₁.tensor Q₁) R₁ (P₂.tensor Q₂) R₂).comp
              (bimoduleHomBoxtimes (associatorInvHom P₁ Q₁ R₁) (associatorInvHom P₂ Q₂ R₂))))).comp
          (bimoduleHomBoxtimes (associatorHom P₁ Q₁ R₁) (associatorHom P₂ Q₂ R₂)) := by
        simp only [Bimodule.Hom.comp_assoc, hbox_id, Bimodule.Hom.comp_id]
    _ = ((associatorHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).comp
          ((associatorInvHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).comp
            ((leftWhisker (P₁.boxtimes P₂) (bimoduleTensorShuffleHom Q₁ R₁ Q₂ R₂)).comp
              (bimoduleTensorShuffleHom P₁ (Q₁.tensor R₁) P₂ (Q₂.tensor R₂))))).comp
          (bimoduleHomBoxtimes (associatorHom P₁ Q₁ R₁) (associatorHom P₂ Q₂ R₂)) := by
        rw [hinv]
    _ = _ := by
        rw [← Bimodule.Hom.comp_assoc
          (associatorHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂))
          (associatorInvHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)),
          associatorHom_inv, Bimodule.Hom.id_comp]

/-- **Master Coherence Theorem #3 (Cohomological Hexagon):**
On cohomology `H`, the forward bar associator equivalence `associatorHEquiv` commutes with the
strict bimodule Eilenberg–Zilber interchange `bimoduleTensorShuffleHom`. -/
theorem bimoduleTensorShuffleHom_associator_mapH
    {C₁ D₁ E₁ F₁ C₂ D₂ E₂ F₂ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁) (R₁ : Bimodule E₁ F₁)
    (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂) (R₂ : Bimodule E₂ F₂)
    (c₁ : C₁.Obj) (c₂ : C₂.Obj) (f₁ : F₁.Obj) (f₂ : F₂.Obj)
    (ξ : ((((P₁.tensor Q₁).tensor R₁).boxtimes ((P₂.tensor Q₂).tensor R₂)).obj
      (c₁, c₂) (f₁, f₂)).H) :
    ((associatorHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).app (c₁, c₂) (f₁, f₂)).mapH
        (((rightWhisker (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂) (R₁.boxtimes R₂)).app
            (c₁, c₂) (f₁, f₂)).mapH
          (((bimoduleTensorShuffleHom (P₁.tensor Q₁) R₁ (P₂.tensor Q₂) R₂).app
              (c₁, c₂) (f₁, f₂)).mapH ξ)) =
      ((leftWhisker (P₁.boxtimes P₂) (bimoduleTensorShuffleHom Q₁ R₁ Q₂ R₂)).app
          (c₁, c₂) (f₁, f₂)).mapH
        (((bimoduleTensorShuffleHom P₁ (Q₁.tensor R₁) P₂ (Q₂.tensor R₂)).app
            (c₁, c₂) (f₁, f₂)).mapH
          (((bimoduleHomBoxtimes (associatorHom P₁ Q₁ R₁) (associatorHom P₂ Q₂ R₂)).app
              (c₁, c₂) (f₁, f₂)).mapH ξ)) := by
  let lhs := (associatorHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).comp
    ((rightWhisker (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂) (R₁.boxtimes R₂)).comp
      (bimoduleTensorShuffleHom (P₁.tensor Q₁) R₁ (P₂.tensor Q₂) R₂))
  let rhs := ((leftWhisker (P₁.boxtimes P₂) (bimoduleTensorShuffleHom Q₁ R₁ Q₂ R₂)).comp
    (bimoduleTensorShuffleHom P₁ (Q₁.tensor R₁) P₂ (Q₂.tensor R₂))).comp
      (bimoduleHomBoxtimes (associatorHom P₁ Q₁ R₁) (associatorHom P₂ Q₂ R₂))
  have h1 : (lhs.app (c₁, c₂) (f₁, f₂)).mapH ξ = (rhs.app (c₁, c₂) (f₁, f₂)).mapH ξ :=
    congrArg (fun ω => (ω.app (c₁, c₂) (f₁, f₂)).mapH ξ)
      (bimoduleTensorShuffleHom_associator P₁ Q₁ R₁ P₂ Q₂ R₂)
  simpa only [lhs, rhs, Bimodule.Hom.comp, GComplex.Hom.mapH_comp] using h1

/-! ### 5b. Top-level `BarShuffleReassociationMaster` assembly -/

/-- Master unifying assembly combining all four packages of `BarShuffleReassociationAssembly`
across all fifteen `ExoticS4.Lib.Strict.Bar*` leaf modules:
1. `BarCompositionFunctorialityPackage` (`BarCompose`, `BarComposeMap`),
2. `BarReassociationCoherencePackage` (`BarReassociateLinear`, `BarReassociate`, `BarCoherence`),
3. `BarTailShuffleMonoidalPackage` (`BarShuffleCore`, `BarShuffle`, `BarShuffleAssoc`,
   `BarShuffleUnit`, `BarShuffleNaturality`, `BarShuffleSymmetry`), and
4. `BarTensorShuffleMonoidalPackage` (`BarTensorShuffle`, `BarTensorShuffleAssoc`,
   `BarTensorShuffleSymmetry`, `BarTensorShuffleUnit`),
coupled by the strict bimodule interchange–associator hexagon. -/
structure BarShuffleReassociationMaster
    {C₁ D₁ E₁ F₁ G₁ C₂ D₂ E₂ F₂ C₃ D₃ E₃ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁) (R₁ : Bimodule E₁ F₁) (S₁ : Bimodule F₁ G₁)
    (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂) (R₂ : Bimodule E₂ F₂)
    (P₃ : Bimodule C₃ D₃) (Q₃ : Bimodule D₃ E₃)
    (c₁ : C₁.Obj) (c₂ : C₂.Obj) (c₃ : C₃.Obj)
    (d₁ : D₁.Obj) (d₂ : D₂.Obj) (d₃ : D₃.Obj) where
  /-- Section 1: horizontal bar composition and functoriality package on `(P₁, Q₁)`. -/
  composePkg : BarCompositionFunctorialityPackage P₁ Q₁
  /-- Section 2: linear/differential bar reassociation and pentagon package on `(P₁, Q₁, R₁, S₁)`.
  -/
  reassocPkg : BarReassociationCoherencePackage P₁ Q₁ R₁ S₁
  /-- Section 3: symmetric monoidal bar-tail Eilenberg–Zilber shuffle package. -/
  tailShufflePkg :
    BarTailShuffleMonoidalPackage (P₁.left c₁) (P₂.left c₂) (P₃.left c₃) d₁ d₂ d₃
  /-- Section 4: symmetric monoidal two-sided bar tensor shuffle and bimodule interchange package.
  -/
  tensorShufflePkg : BarTensorShuffleMonoidalPackage P₁ Q₁ P₂ Q₂ P₃ Q₃
  /-- Section 5: strict bimodule interchange–associator hexagon for `(P₁, Q₁, R₁)` and
  `(P₂, Q₂, R₂)`. -/
  interchange_associator :
    (associatorHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).comp
      ((rightWhisker (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂) (R₁.boxtimes R₂)).comp
        (bimoduleTensorShuffleHom (P₁.tensor Q₁) R₁ (P₂.tensor Q₂) R₂)) =
    ((leftWhisker (P₁.boxtimes P₂) (bimoduleTensorShuffleHom Q₁ R₁ Q₂ R₂)).comp
      (bimoduleTensorShuffleHom P₁ (Q₁.tensor R₁) P₂ (Q₂.tensor R₂))).comp
        (bimoduleHomBoxtimes (associatorHom P₁ Q₁ R₁) (associatorHom P₂ Q₂ R₂))

namespace BarShuffleReassociationMaster

/-- Canonical constructor assembling all fifteen `Strict.Bar*` leaves into one unified master
package. -/
def build {C₁ D₁ E₁ F₁ G₁ C₂ D₂ E₂ F₂ C₃ D₃ E₃ : DGCat k}
    (P₁ : Bimodule C₁ D₁) (Q₁ : Bimodule D₁ E₁) (R₁ : Bimodule E₁ F₁) (S₁ : Bimodule F₁ G₁)
    (P₂ : Bimodule C₂ D₂) (Q₂ : Bimodule D₂ E₂) (R₂ : Bimodule E₂ F₂)
    (P₃ : Bimodule C₃ D₃) (Q₃ : Bimodule D₃ E₃)
    (c₁ : C₁.Obj) (c₂ : C₂.Obj) (c₃ : C₃.Obj)
    (d₁ : D₁.Obj) (d₂ : D₂.Obj) (d₃ : D₃.Obj) :
    BarShuffleReassociationMaster P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ P₃ Q₃ c₁ c₂ c₃ d₁ d₂ d₃ where
  composePkg := BarCompositionFunctorialityPackage.ofBimodules P₁ Q₁
  reassocPkg := BarReassociationCoherencePackage.ofQuadruple P₁ Q₁ R₁ S₁
  tailShufflePkg :=
    BarTailShuffleMonoidalPackage.ofLeftModules (P₁.left c₁) (P₂.left c₂) (P₃.left c₃) d₁ d₂ d₃
  tensorShufflePkg := BarTensorShuffleMonoidalPackage.ofTriples P₁ Q₁ P₂ Q₂ P₃ Q₃
  interchange_associator := bimoduleTensorShuffleHom_associator P₁ Q₁ R₁ P₂ Q₂ R₂

/-- Master simultaneous coherence statement: Mac Lane pentagon coherence, strict Koszul braiding
involution on two-sided bar shuffles, bar-tail associativity, and the bimodule
interchange–associator hexagon all hold simultaneously inside a single master assembly. -/
theorem master_full_coherence
    {C₁ D₁ E₁ F₁ G₁ C₂ D₂ E₂ F₂ C₃ D₃ E₃ : DGCat k}
    {P₁ : Bimodule C₁ D₁} {Q₁ : Bimodule D₁ E₁} {R₁ : Bimodule E₁ F₁} {S₁ : Bimodule F₁ G₁}
    {P₂ : Bimodule C₂ D₂} {Q₂ : Bimodule D₂ E₂} {R₂ : Bimodule E₂ F₂}
    {P₃ : Bimodule C₃ D₃} {Q₃ : Bimodule D₃ E₃}
    {c₁ : C₁.Obj} {c₂ : C₂.Obj} {c₃ : C₃.Obj}
    {d₁ : D₁.Obj} {d₂ : D₂.Obj} {d₃ : D₃.Obj}
    (Ω : BarShuffleReassociationMaster P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ P₃ Q₃ c₁ c₂ c₃ d₁ d₂ d₃)
    (e₁ : E₁.Obj) (e₂ : E₂.Obj) (f₁ : F₁.Obj) (f₂ : F₂.Obj)
    (ξ : ((((P₁.tensor Q₁).tensor R₁).boxtimes ((P₂.tensor Q₂).tensor R₂)).obj
      (c₁, c₂) (f₁, f₂)).H) :
    (associatorHom P₁ Q₁ (R₁.tensor S₁)).comp (associatorHom (P₁.tensor Q₁) R₁ S₁) =
        ((Bimodule.Hom.id P₁).tensor (associatorHom Q₁ R₁ S₁)).comp
          ((associatorHom P₁ (Q₁.tensor R₁) S₁).comp
            ((associatorHom P₁ Q₁ R₁).tensor (Bimodule.Hom.id S₁))) ∧
      (barTensorSwap (Q₁.right e₁) (Q₂.right e₂) (P₁.left c₁) (P₂.left c₂)).comp
          (Ω.tensorShufflePkg.interchange₁₂.app (c₁, c₂) (e₁, e₂)) =
        ((bimoduleTensorShuffleHom P₂ Q₂ P₁ Q₁).app (c₂, c₁) (e₂, e₁)).comp
          (GComplex.koszulHom (tensorObj P₁ Q₁ c₁ e₁) (tensorObj P₂ Q₂ c₂ e₂)) ∧
      ((associatorHom (P₁.boxtimes P₂) (Q₁.boxtimes Q₂) (R₁.boxtimes R₂)).app
          (c₁, c₂) (f₁, f₂)).mapH
          (((rightWhisker (bimoduleTensorShuffleHom P₁ Q₁ P₂ Q₂) (R₁.boxtimes R₂)).app
              (c₁, c₂) (f₁, f₂)).mapH
            (((bimoduleTensorShuffleHom (P₁.tensor Q₁) R₁ (P₂.tensor Q₂) R₂).app
                (c₁, c₂) (f₁, f₂)).mapH ξ)) =
        ((leftWhisker (P₁.boxtimes P₂) (bimoduleTensorShuffleHom Q₁ R₁ Q₂ R₂)).app
            (c₁, c₂) (f₁, f₂)).mapH
          (((bimoduleTensorShuffleHom P₁ (Q₁.tensor R₁) P₂ (Q₂.tensor R₂)).app
              (c₁, c₂) (f₁, f₂)).mapH
            (((bimoduleHomBoxtimes (associatorHom P₁ Q₁ R₁) (associatorHom P₂ Q₂ R₂)).app
                (c₁, c₂) (f₁, f₂)).mapH ξ)) :=
  ⟨Ω.reassocPkg.pentagon,
   Ω.tensorShufflePkg.braid_hom c₁ c₂ e₁ e₂,
   bimoduleTensorShuffleHom_associator_mapH P₁ Q₁ R₁ P₂ Q₂ R₂ c₁ c₂ f₁ f₂ ξ⟩

/-- Over a field `K`, objectwise quasi-isomorphisms of composable dg bimodules preserve
quasi-isomorphism across iterated bar composition compatibly with reassociation and `CohGE`
bounds. -/
theorem master_field_quasiIso_reassociation
    {K : Type} [Field K] {C D E F : DGCat K}
    {P P' : Bimodule C D} {Q Q' : Bimodule D E} {R R' : Bimodule E F}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q') (χ : Bimodule.Hom R R')
    (hφ : ObjectwiseQuasiIso φ) (hψ : ObjectwiseQuasiIso ψ) (hχ : ObjectwiseQuasiIso χ)
    (c : C.Obj) (f : F.Obj) (n : ℤ) (ξ : (tensorObj (P.tensor Q) R c f).H) :
    ObjectwiseQuasiIso ((φ.tensor ψ).tensor χ) ∧
      ObjectwiseQuasiIso (φ.tensor (ψ.tensor χ)) ∧
      associatorHEquiv P' Q' R' c f ((((φ.tensor ψ).tensor χ).app c f).mapH ξ) =
        ((φ.tensor (ψ.tensor χ)).app c f).mapH (associatorHEquiv P Q R c f ξ) ∧
      ((tensorObj (P.tensor Q) R c f).CohGE n ↔ (tensorObj P' (Q'.tensor R') c f).CohGE n) := by
  have hL : ObjectwiseQuasiIso ((φ.tensor ψ).tensor χ) :=
    hom_tensor_quasiIso (φ.tensor ψ) χ (hom_tensor_quasiIso φ ψ hφ hψ) hχ
  have hR : ObjectwiseQuasiIso (φ.tensor (ψ.tensor χ)) :=
    hom_tensor_quasiIso φ (ψ.tensor χ) hφ (hom_tensor_quasiIso ψ χ hψ hχ)
  refine ⟨hL, hR, associatorHEquiv_natural φ ψ χ c f ξ, ?_⟩
  exact (cohGE_iff_of_quasiIso (((φ.tensor ψ).tensor χ).app c f) (hL c f) n).trans
    (cohGE_iff_of_quasiIso (barAssoc P' Q' R' c f) (barAssoc_quasiIso P' Q' R' c f) n)

end BarShuffleReassociationMaster

end MasterAssembly

end ExoticS4.Strict.BarShuffleReassociationAssembly
