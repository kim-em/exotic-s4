/-
Flagship pure-library assembly of strict dg bimodules, bimodule twists, bar endpoint and
first-factor cone maps, left/right bar units, bar-tested unit equivalences, Mac Lane unit
triangles, normalized cyclic Hochschild trace modules, internal differentials, total bigradings,
raw cyclic boundaries, raw-to-normalized trace projections, and internal cyclic bar shuffles
(Route S K.0, K.9; Paper F §2.1–§2.5, §5; Paper X l.243–262, 1752–1756, 5857–5864).
-/
module

public import ExoticS4.Lib.Strict.Bimodule
public import ExoticS4.Lib.Strict.BimoduleTwist
public import ExoticS4.Lib.Strict.BarEndpoint
public import ExoticS4.Lib.Strict.BarFirst
public import ExoticS4.Lib.Strict.BarFirstCone
public import ExoticS4.Lib.Strict.BarUnit
public import ExoticS4.Lib.Strict.BarRightUnit
public import ExoticS4.Lib.Strict.BarUnitEquivalences
public import ExoticS4.Lib.Strict.BarUnitTriangle
public import ExoticS4.Lib.Strict.TraceModules
public import ExoticS4.Lib.Strict.TraceInternal
public import ExoticS4.Lib.Strict.TraceGrading
public import ExoticS4.Lib.Strict.TraceBoundary
public import ExoticS4.Lib.Strict.TraceNormalization
public import ExoticS4.Lib.Strict.TraceShuffleInternal

/-!
# Strict Bar-Unit, Cone, and Cyclic Trace-Normalization Assembly

This pure-library flagship assembly unifies all fifteen strict bimodule-bar, bar-unit,
bar-cone, and cyclic Hochschild trace-normalization leaves of `ExoticS4/Lib/Strict/` into
five interoperable sections:

1. **Section 1 — Strict DG-Bimodules, Twists & Bar Endpoint/First-Factor Cones**
   (`Bimodule`, `BimoduleTwist`, `BarEndpoint`, `BarFirst`, `BarFirstCone`):
   functorial calculus of `restrictSource`, `restrictTarget`, and `twist`; external product of
   dg functors and twist commutation with `boxtimes`; parity, linearity, interchange, chain-map,
   and chain-homotopy theorems for `barMapLinear` and `barMapFirst`; an explicit two-sided
   bigraded chain isomorphism between `barTensor (RightModule.cone φ) L` and
   `GComplex.cone (barMapRight φ L)` yielding an exact acyclicity equivalence and bimodule-bar
   quasi-isomorphism descent; and the bundled `StrictBimoduleBarConePackage`.
2. **Section 2 — Left/Right Bar Units, Unit Equivalences & Mac Lane Unit Triangles**
   (`BarUnit`, `BarRightUnit`, `BarUnitEquivalences`, `BarUnitTriangle`):
   explicit chain-homotopy deformation retracts (`leftUnitSection`, `rightUnitSection`) and
   canonical cohomology equivalences for both bar units; strict compatibility of `leftUnitHom`
   and `rightUnitHom` with target/source restriction and twisting; bar-tested unit cohomology
   equivalences; both the objectwise cohomology-level and localized-category Mac Lane unit
   triangles (`associatorInvHom_triangle_mapH`, `associatorHom_triangle_mapH`, localized unit
   isomorphisms and naturality); and the bundled `StrictBarUnitCoherencePackage`.
3. **Section 3 — Cyclic Hochschild Trace Modules, Internal Differentials & Gradings**
   (`TraceModules`, `TraceInternal`, `TraceGrading`, `TraceBoundary`):
   off-diagonal chain isomorphism of `reduceHom`; upgrade of normalized `Trace.map` to a strict
   bigraded chain functor `internalMapHom` on `internalComplex` compatible with `insertZeroHom`
   and `projectZeroHom` (ordinary and twisted); upgrade of raw cyclic tensors to a strict
   bigraded chain functor `rawComplexMapHom` on `rawComplex` commuting with `rawNoncyclic`,
   `rawRotate`, `rawCyclic`, and `rawBoundary`; and the bundled `StrictCyclicTraceInternalPackage`.
4. **Section 4 — Raw-to-Normalized Trace Projection & Internal Bar Shuffle**
   (`TraceNormalization`, `TraceShuffleInternal`):
   upgrade of `normalizeTail`, `normalizeLayer`, and `normalize` to surjective bigraded internal
   chain maps `normalizeInternalHom` natural in strict bimodule morphisms and compatible with
   length-zero insertions; anticommutation, bidegree `(1,0)`, naturality, and leading-identity
   cancellation of `rawBoundaryToNormalized`; construction of `rawNoncyclicComplex` and proof that
   `rawShuffleInternal` upgrades to a chain map `rawShuffleNoncyclicHom` on noncyclic complexes
   and composes to `normalizedShuffleFromRaw`; and the bundled `TraceNormalizationShufflePackage`.
5. **Section 5 — Master Strict Bar-Unit & Trace-Normalization Unifying Assembly**:
   top-level bundled structures `StrictBarTraceBimoduleMaster` and
   `StrictBarTraceNormalizationMaster` together with cross-leaf synthesis theorems linking bar
   units, diagonal unit coincidence, unit-associator coherence, bar pentagons, first-factor
   cones, trace normalization, and cyclic bar shuffles across all fifteen leaves.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Lib.Strict.StrictBarTraceNormalizationAssembly

open TensorProduct DirectSum CategoryTheory
open ExoticS4 ExoticS4.DGCat ExoticS4.DGCat.BarEndpoint
open ExoticS4.Strict ExoticS4.Strict.Bimodule ExoticS4.Strict.Trace

/-! ## 1. Strict DG-Bimodules, Twists & Bar Endpoint/First-Factor Cones -/

section HomologicalCohomologyHelpers

variable {k : Type} [CommRing k]

/-- Composition of two chain-map quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_comp {A B C : GComplex k} {f : GComplex.Hom A B} {g : GComplex.Hom B C}
    (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso := by
  have h : (g.comp f).mapH = g.mapH ∘ₗ f.mapH := LinearMap.ext (g.mapH_comp f)
  change Function.Bijective (g.comp f).mapH
  rw [h]
  exact hg.comp hf

/-- The identity chain map is a quasi-isomorphism. -/
theorem quasiIso_id (A : GComplex k) : (GComplex.Hom.id A).QuasiIso :=
  (GComplex.Hom.id A).quasiIso_of_bijective Function.bijective_id

/-- Chain maps inducing equal maps on cohomology share the quasi-isomorphism property. -/
theorem quasiIso_iff_of_mapH_eq {A B : GComplex k} {f g : GComplex.Hom A B}
    (h : ∀ ξ, f.mapH ξ = g.mapH ξ) : f.QuasiIso ↔ g.QuasiIso := by
  have he : f.mapH = g.mapH := LinearMap.ext h
  change Function.Bijective f.mapH ↔ Function.Bijective g.mapH
  rw [he]

/-- Chain maps with equal underlying linear maps induce equal maps on cohomology. -/
theorem mapH_eq_of_f_eq {A B : GComplex k} {f g : GComplex.Hom A B}
    (h : ∀ x, f.f x = g.f x) (ξ : A.H) : f.mapH ξ = g.mapH ξ :=
  GComplex.Hom.mapH_congr h ξ

/-- Chain-homotopic chain maps induce identical maps on total cohomology. -/
theorem mapH_eq_of_homotopy {A B : GComplex k} {f g : GComplex.Hom A B}
    (H : A.V →ₗ[k] B.V)
    (hH : ∀ x, B.d (H x) + H (A.d x) = f.f x - g.f x) (ξ : A.H) :
    f.mapH ξ = g.mapH ξ := by
  obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
  rw [f.mapH_cls x hx, g.mapH_cls x hx]
  refine B.cls_eq_of_sub_eq_d (f.map_closed hx) (g.map_closed hx) (H x) ?_
  have h := hH x
  rw [hx, map_zero, add_zero] at h
  exact h

/-- Total cohomology linear isomorphism induced by a quasi-isomorphism. -/
def hEquivOfQuasiIso {A B : GComplex k} (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) :
    A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofBijective φ.mapH hφ

/-- A pair of mutual chain-homotopy inverses yields an explicit cohomology equivalence. -/
def hEquivOfRetract {A B : GComplex k} (f : GComplex.Hom A B) (s : GComplex.Hom B A)
    (K : A.V →ₗ[k] A.V)
    (hfs : ∀ y, f.f (s.f y) = y)
    (hK : ∀ x, A.d (K x) + K (A.d x) = x - s.f (f.f x)) :
    A.H ≃ₗ[k] B.H where
  toLinearMap := f.mapH
  invFun := s.mapH
  left_inv ξ := by
    change s.mapH (f.mapH ξ) = ξ
    have h := mapH_eq_of_homotopy (f := GComplex.Hom.id A) (g := s.comp f) K hK ξ
    rw [GComplex.Hom.mapH_id, GComplex.Hom.mapH_comp] at h
    exact h.symm
  right_inv η := by
    change f.mapH (s.mapH η) = η
    rw [← GComplex.Hom.mapH_comp, mapH_eq_of_f_eq (g := GComplex.Hom.id B) hfs,
      GComplex.Hom.mapH_id]

/-- Evaluating the explicit retract equivalence on a cohomology class applies `f.mapH`. -/
@[simp] theorem hEquivOfRetract_apply {A B : GComplex k} (f : GComplex.Hom A B)
    (s : GComplex.Hom B A) (K : A.V →ₗ[k] A.V)
    (hfs : ∀ y, f.f (s.f y) = y)
    (hK : ∀ x, A.d (K x) + K (A.d x) = x - s.f (f.f x)) (ξ : A.H) :
    hEquivOfRetract f s K hfs hK ξ = f.mapH ξ := rfl

/-- Evaluating the inverse of the retract equivalence applies `s.mapH`. -/
@[simp] theorem hEquivOfRetract_symm_apply {A B : GComplex k} (f : GComplex.Hom A B)
    (s : GComplex.Hom B A) (K : A.V →ₗ[k] A.V)
    (hfs : ∀ y, f.f (s.f y) = y)
    (hK : ∀ x, A.d (K x) + K (A.d x) = x - s.f (f.f x)) (η : B.H) :
    (hEquivOfRetract f s K hfs hK).symm η = s.mapH η := rfl

/-- A chain map with a strict two-sided chain inverse is a quasi-isomorphism. -/
theorem quasiIso_of_chainInv {A B : GComplex k} (f : GComplex.Hom A B) (g : GComplex.Hom B A)
    (hfg : ∀ y, f.f (g.f y) = y) (hgf : ∀ x, g.f (f.f x) = x) : f.QuasiIso := by
  refine ⟨Function.LeftInverse.injective (g := g.mapH) fun ξ => ?_,
    Function.RightInverse.surjective (g := g.mapH) fun η => ?_⟩
  · rw [← GComplex.Hom.mapH_comp, mapH_eq_of_f_eq (g := GComplex.Hom.id A) hgf,
      GComplex.Hom.mapH_id]
  · rw [← GComplex.Hom.mapH_comp, mapH_eq_of_f_eq (g := GComplex.Hom.id B) hfg,
      GComplex.Hom.mapH_id]

/-- Acyclicity is invariant under strict chain isomorphism. -/
theorem acyclic_iff_of_chainIso {A B : GComplex k} (f : GComplex.Hom A B) (g : GComplex.Hom B A)
    (hfg : ∀ y, f.f (g.f y) = y) (hgf : ∀ x, g.f (f.f x) = x) :
    A.Acyclic ↔ B.Acyclic := by
  constructor
  · intro hA
    refine GComplex.acyclic_of_cycles_bound fun y hy => ?_
    have hgy : A.d (g.f y) = 0 := by rw [← g.comm_apply, hy, map_zero]
    obtain ⟨u, hu⟩ := hA.cycle_bounds (g.f y) hgy
    refine ⟨f.f u, ?_⟩
    rw [← f.comm_apply, hu, hfg]
  · intro hB
    refine GComplex.acyclic_of_cycles_bound fun x hx => ?_
    have hfx : B.d (f.f x) = 0 := by rw [← f.comm_apply, hx, map_zero]
    obtain ⟨v, hv⟩ := hB.cycle_bounds (f.f x) hfx
    refine ⟨g.f v, ?_⟩
    rw [← g.comm_apply, hv, hgf]

end HomologicalCohomologyHelpers

section BimoduleTwistCalculus

variable {k : Type} [CommRing k] {A B C D E F : DGCat k}

/-- Source restriction of the identity bimodule morphism is the identity. -/
theorem restrictSource_hom_id (P : Bimodule C D) (G : DGFunctor A C) :
    (Hom.id P).restrictSource G = Hom.id (P.restrictSource G) :=
  Hom.ext fun _ _ _ => rfl

/-- Source restriction preserves composition of strict bimodule morphisms. -/
theorem restrictSource_hom_comp {P Q R : Bimodule C D} (ψ : Hom Q R) (φ : Hom P Q)
    (G : DGFunctor A C) :
    (ψ.comp φ).restrictSource G = (ψ.restrictSource G).comp (φ.restrictSource G) :=
  Hom.ext fun _ _ _ => rfl

/-- Target restriction of the identity bimodule morphism is the identity. -/
theorem restrictTarget_hom_id (P : Bimodule C D) (G : DGFunctor E D) :
    (Hom.id P).restrictTarget G = Hom.id (P.restrictTarget G) :=
  Hom.ext fun _ _ _ => rfl

/-- Target restriction preserves composition of strict bimodule morphisms. -/
theorem restrictTarget_hom_comp {P Q R : Bimodule C D} (ψ : Hom Q R) (φ : Hom P Q)
    (G : DGFunctor E D) :
    (ψ.comp φ).restrictTarget G = (ψ.restrictTarget G).comp (φ.restrictTarget G) :=
  Hom.ext fun _ _ _ => rfl

/-- Strict bimodule morphism induced by twisting a morphism along an endofunctor `T`. -/
abbrev twistHom {P Q : Bimodule C C} (φ : Hom P Q) (T : DGFunctor C C) :
    Hom (P.twist T) (Q.twist T) :=
  φ.restrictTarget T

/-- Twisting the identity bimodule map yields the identity on the twisted bimodule. -/
theorem twistHom_id (P : Bimodule C C) (T : DGFunctor C C) :
    twistHom (Hom.id P) T = Hom.id (P.twist T) :=
  restrictTarget_hom_id P T

/-- Twisting preserves composition of strict bimodule morphisms. -/
theorem twistHom_comp {P Q R : Bimodule C C} (ψ : Hom Q R) (φ : Hom P Q) (T : DGFunctor C C) :
    twistHom (ψ.comp φ) T = (twistHom ψ T).comp (twistHom φ T) :=
  restrictTarget_hom_comp ψ φ T

/-- Source and target restriction commute strictly on bimodule objects. -/
theorem restrictSource_restrictTarget (P : Bimodule C D) (G : DGFunctor A C) (H : DGFunctor E D) :
    (P.restrictSource G).restrictTarget H = (P.restrictTarget H).restrictSource G := rfl

/-- Source and target restriction commute strictly on bimodule morphisms. -/
theorem hom_restrictSource_restrictTarget {P Q : Bimodule C D} (φ : Hom P Q)
    (G : DGFunctor A C) (H : DGFunctor E D) :
    (φ.restrictSource G).restrictTarget H = (φ.restrictTarget H).restrictSource G :=
  Hom.ext fun _ _ _ => rfl

/-- Canonical isomorphism identifying restriction along `DGFunctor.id` on the source. -/
def restrictSourceIdIso (P : Bimodule C D) : Hom (P.restrictSource (DGFunctor.id C)) P where
  app c d := GComplex.Hom.id (P.obj c d)
  natural_right a b d x f := by
    change ((P.right d).act a b).f (TensorProduct.map LinearMap.id LinearMap.id (x ⊗ₜ f)) = _
    rfl
  natural_left _ _ _ _ _ := rfl

/-- Inverse of `restrictSourceIdIso`. -/
def restrictSourceIdIsoInv (P : Bimodule C D) : Hom P (P.restrictSource (DGFunctor.id C)) where
  app c d := GComplex.Hom.id (P.obj c d)
  natural_right a b d x f := by
    change ((P.right d).act a b).f (x ⊗ₜ f) =
      ((P.right d).act a b).f (TensorProduct.map LinearMap.id LinearMap.id (x ⊗ₜ f))
    rfl
  natural_left _ _ _ _ _ := rfl

/-- `restrictSourceIdIso` and `restrictSourceIdIsoInv` are strict mutual inverses. -/
theorem restrictSourceIdIso_inv (P : Bimodule C D) :
    (restrictSourceIdIso P).comp (restrictSourceIdIsoInv P) = Hom.id P ∧
      (restrictSourceIdIsoInv P).comp (restrictSourceIdIso P) =
        Hom.id (P.restrictSource (DGFunctor.id C)) :=
  ⟨Hom.ext fun _ _ _ => rfl, Hom.ext fun _ _ _ => rfl⟩

/-- Canonical isomorphism identifying restriction along `DGFunctor.id` on the target. -/
def restrictTargetIdIso (P : Bimodule C D) : Hom (P.restrictTarget (DGFunctor.id D)) P where
  app c d := GComplex.Hom.id (P.obj c d)
  natural_right _ _ _ _ _ := rfl
  natural_left c d e g x := by
    change (P.act c d e).f (TensorProduct.map LinearMap.id LinearMap.id (g ⊗ₜ x)) = _
    rfl

/-- Inverse of `restrictTargetIdIso`. -/
def restrictTargetIdIsoInv (P : Bimodule C D) : Hom P (P.restrictTarget (DGFunctor.id D)) where
  app c d := GComplex.Hom.id (P.obj c d)
  natural_right _ _ _ _ _ := rfl
  natural_left c d e g x := by
    change (P.act c d e).f (g ⊗ₜ x) =
      (P.act c d e).f (TensorProduct.map LinearMap.id LinearMap.id (g ⊗ₜ x))
    rfl

/-- `restrictTargetIdIso` and `restrictTargetIdIsoInv` are strict mutual inverses. -/
theorem restrictTargetIdIso_inv (P : Bimodule C D) :
    (restrictTargetIdIso P).comp (restrictTargetIdIsoInv P) = Hom.id P ∧
      (restrictTargetIdIsoInv P).comp (restrictTargetIdIso P) =
        Hom.id (P.restrictTarget (DGFunctor.id D)) :=
  ⟨Hom.ext fun _ _ _ => rfl, Hom.ext fun _ _ _ => rfl⟩

/-- Canonical isomorphism identifying source restriction along a composite functor. -/
def restrictSourceCompIso (P : Bimodule C D) (G : DGFunctor A B) (H : DGFunctor B C) :
    Hom (P.restrictSource (G.comp H)) ((P.restrictSource H).restrictSource G) where
  app a d := GComplex.Hom.id (P.obj (H.obj (G.obj a)) d)
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Inverse of `restrictSourceCompIso`. -/
def restrictSourceCompIsoInv (P : Bimodule C D) (G : DGFunctor A B) (H : DGFunctor B C) :
    Hom ((P.restrictSource H).restrictSource G) (P.restrictSource (G.comp H)) where
  app a d := GComplex.Hom.id (P.obj (H.obj (G.obj a)) d)
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- `restrictSourceCompIso` and its inverse are strict mutual inverses. -/
theorem restrictSourceCompIso_inv (P : Bimodule C D) (G : DGFunctor A B) (H : DGFunctor B C) :
    (restrictSourceCompIso P G H).comp (restrictSourceCompIsoInv P G H) =
        Hom.id ((P.restrictSource H).restrictSource G) ∧
      (restrictSourceCompIsoInv P G H).comp (restrictSourceCompIso P G H) =
        Hom.id (P.restrictSource (G.comp H)) :=
  ⟨Hom.ext fun _ _ _ => rfl, Hom.ext fun _ _ _ => rfl⟩

/-- Canonical isomorphism identifying target restriction along a composite functor. -/
def restrictTargetCompIso (P : Bimodule C D) (G : DGFunctor F E) (H : DGFunctor E D) :
    Hom (P.restrictTarget (G.comp H)) ((P.restrictTarget H).restrictTarget G) where
  app c f := GComplex.Hom.id (P.obj c (H.obj (G.obj f)))
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Inverse of `restrictTargetCompIso`. -/
def restrictTargetCompIsoInv (P : Bimodule C D) (G : DGFunctor F E) (H : DGFunctor E D) :
    Hom ((P.restrictTarget H).restrictTarget G) (P.restrictTarget (G.comp H)) where
  app c f := GComplex.Hom.id (P.obj c (H.obj (G.obj f)))
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- `restrictTargetCompIso` and its inverse are strict mutual inverses. -/
theorem restrictTargetCompIso_inv (P : Bimodule C D) (G : DGFunctor F E) (H : DGFunctor E D) :
    (restrictTargetCompIso P G H).comp (restrictTargetCompIsoInv P G H) =
        Hom.id ((P.restrictTarget H).restrictTarget G) ∧
      (restrictTargetCompIsoInv P G H).comp (restrictTargetCompIso P G H) =
        Hom.id (P.restrictTarget (G.comp H)) :=
  ⟨Hom.ext fun _ _ _ => rfl, Hom.ext fun _ _ _ => rfl⟩

/-- Target-restricted functor bimodule agrees strictly with source-and-target restricted
diagonal. -/
theorem ofFunctor_restrictTarget_eq (G : DGFunctor C D) (H : DGFunctor E D) :
    (ofFunctor G).restrictTarget H = ((diagonal D).restrictSource G).restrictTarget H := rfl

/-- Objectwise quasi-isomorphisms are preserved under source restriction. -/
theorem restrictSource_quasiIso {P Q : Bimodule C D} {φ : Hom P Q}
    (hφ : ∀ c d, (φ.app c d).QuasiIso) (G : DGFunctor A C) (a : A.Obj) (d : D.Obj) :
    ((φ.restrictSource G).app a d).QuasiIso :=
  hφ (G.obj a) d

/-- Objectwise quasi-isomorphisms are preserved under target restriction. -/
theorem restrictTarget_quasiIso {P Q : Bimodule C D} {φ : Hom P Q}
    (hφ : ∀ c d, (φ.app c d).QuasiIso) (G : DGFunctor E D) (c : C.Obj) (e : E.Obj) :
    ((φ.restrictTarget G).app c e).QuasiIso :=
  hφ c (G.obj e)

/-- Objectwise quasi-isomorphisms are preserved under twisting along an endofunctor. -/
theorem twistHom_quasiIso {P Q : Bimodule C C} {φ : Hom P Q}
    (hφ : ∀ a b, (φ.app a b).QuasiIso) (T : DGFunctor C C) (a b : C.Obj) :
    ((twistHom φ T).app a b).QuasiIso :=
  hφ a (T.obj b)

/-- A strict objectwise quasi-isomorphism induces a quasi-isomorphism on every left and right
module slice. -/
theorem hom_slices_quasiIso {P Q : Bimodule C D} {φ : Hom P Q}
    (hφ : ∀ c d, (φ.app c d).QuasiIso) (c : C.Obj) (d : D.Obj) :
    ((φ.left c).app d).QuasiIso ∧ ((φ.right d).app c).QuasiIso :=
  ⟨hφ c d, hφ c d⟩

/-- External tensor product of two strict dg functors on `DGCat.tensor`. -/
def dgFunctorTensor {C₁ D₁ C₂ D₂ : DGCat k}
    (F₁ : DGFunctor C₁ D₁) (F₂ : DGFunctor C₂ D₂) :
    DGFunctor (C₁.tensor C₂) (D₁.tensor D₂) where
  obj p := (F₁.obj p.1, F₂.obj p.2)
  map a b := (F₁.map a.1 b.1).tensorMap (F₂.map a.2 b.2)
  map_id a := by
    rcases a with ⟨a₁, a₂⟩
    change (F₁.map a₁ a₁).f (C₁.id a₁) ⊗ₜ[k] (F₂.map a₂ a₂).f (C₂.id a₂) =
      D₁.id (F₁.obj a₁) ⊗ₜ[k] D₂.id (F₂.obj a₂)
    rw [F₁.map_id, F₂.map_id]
  map_comp a b c f g := by
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    rcases c with ⟨c₁, c₂⟩
    let F12ac := (F₁.map a₁ c₁).tensorMap (F₂.map a₂ c₂)
    let F12bc := (F₁.map b₁ c₁).tensorMap (F₂.map b₂ c₂)
    let F12ab := (F₁.map a₁ b₁).tensorMap (F₂.map a₂ b₂)
    let lhs : (((C₁.Hom b₁ c₁).tensor (C₂.Hom b₂ c₂)).tensor
        ((C₁.Hom a₁ b₁).tensor (C₂.Hom a₂ b₂))).V →ₗ[k]
        ((D₁.Hom (F₁.obj a₁) (F₁.obj c₁)).tensor (D₂.Hom (F₂.obj a₂) (F₂.obj c₂))).V :=
      F12ac.f ∘ₗ ((C₁.tensor C₂).comp (a₁, a₂) (b₁, b₂) (c₁, c₂)).f
    let rhs : (((C₁.Hom b₁ c₁).tensor (C₂.Hom b₂ c₂)).tensor
        ((C₁.Hom a₁ b₁).tensor (C₂.Hom a₂ b₂))).V →ₗ[k]
        ((D₁.Hom (F₁.obj a₁) (F₁.obj c₁)).tensor (D₂.Hom (F₂.obj a₂) (F₂.obj c₂))).V :=
      ((D₁.tensor D₂).comp (F₁.obj a₁, F₂.obj a₂) (F₁.obj b₁, F₂.obj b₂)
        (F₁.obj c₁, F₂.obj c₂)).f ∘ₗ TensorProduct.map F12bc.f F12ab.f
    suffices h : lhs = rhs from LinearMap.congr_fun h (g ⊗ₜ[k] f)
    refine GComplex.tensor_hom_ext₂ (C₁.Hom b₁ c₁) (C₂.Hom b₂ c₂)
      (C₁.Hom a₁ b₁) (C₂.Hom a₂ b₂)
      fun _ _ hg₂ qg₂ hf₁ qf₁ _ _ g₁ g₂ f₁ f₂ _ hg₂m hf₁m _ => ?_
    have hg₂F : (F₂.map b₂ c₂).f g₂ ∈ (D₂.Hom (F₂.obj b₂) (F₂.obj c₂)).deg hg₂ qg₂ :=
      (F₂.map b₂ c₂).deg_le hg₂ qg₂ hg₂m
    have hf₁F : (F₁.map a₁ b₁).f f₁ ∈ (D₁.Hom (F₁.obj a₁) (F₁.obj b₁)).deg hf₁ qf₁ :=
      (F₁.map a₁ b₁).deg_le hf₁ qf₁ hf₁m
    change F12ac.f (((C₁.comp a₁ b₁ c₁).tensorMap (C₂.comp a₂ b₂ c₂)).f
        ((GComplex.middleFour (C₁.Hom b₁ c₁) (C₂.Hom b₂ c₂)
          (C₁.Hom a₁ b₁) (C₂.Hom a₂ b₂)).f ((g₁ ⊗ₜ g₂) ⊗ₜ (f₁ ⊗ₜ f₂)))) =
      ((D₁.comp (F₁.obj a₁) (F₁.obj b₁) (F₁.obj c₁)).tensorMap
        (D₂.comp (F₂.obj a₂) (F₂.obj b₂) (F₂.obj c₂))).f
          ((GComplex.middleFour (D₁.Hom (F₁.obj b₁) (F₁.obj c₁))
            (D₂.Hom (F₂.obj b₂) (F₂.obj c₂)) (D₁.Hom (F₁.obj a₁) (F₁.obj b₁))
            (D₂.Hom (F₂.obj a₂) (F₂.obj b₂))).f
              (((F₁.map b₁ c₁).f g₁ ⊗ₜ (F₂.map b₂ c₂).f g₂) ⊗ₜ
                ((F₁.map a₁ b₁).f f₁ ⊗ₜ (F₂.map a₂ b₂).f f₂)))
    rw [GComplex.middleFour_tmul _ _ _ _ g₁ f₂ hg₂m hf₁m,
      GComplex.middleFour_tmul _ _ _ _ ((F₁.map b₁ c₁).f g₁) ((F₂.map a₂ b₂).f f₂) hg₂F hf₁F,
      map_zsmul, map_zsmul, map_zsmul]
    refine congrArg ((Int.negOnePow (hg₂ * hf₁) : ℤ) • ·) ?_
    change TensorProduct.map (F₁.map a₁ c₁).f (F₂.map a₂ c₂).f
        (TensorProduct.map (C₁.comp a₁ b₁ c₁).f (C₂.comp a₂ b₂ c₂).f
          ((g₁ ⊗ₜ[k] f₁) ⊗ₜ[k] (g₂ ⊗ₜ[k] f₂))) =
      TensorProduct.map (D₁.comp (F₁.obj a₁) (F₁.obj b₁) (F₁.obj c₁)).f
        (D₂.comp (F₂.obj a₂) (F₂.obj b₂) (F₂.obj c₂)).f
        (((F₁.map b₁ c₁).f g₁ ⊗ₜ[k] (F₁.map a₁ b₁).f f₁) ⊗ₜ[k]
          ((F₂.map b₂ c₂).f g₂ ⊗ₜ[k] (F₂.map a₂ b₂).f f₂))
    simp only [TensorProduct.map_tmul, F₁.map_comp, F₂.map_comp]

/-- Canonical strict bimodule isomorphism identifying the external product of twisted bimodules
with the twist of the external product along `dgFunctorTensor`. -/
def boxtimesTwistIso {C₁ C₂ : DGCat k} (P₁ : Bimodule C₁ C₁) (P₂ : Bimodule C₂ C₂)
    (T₁ : DGFunctor C₁ C₁) (T₂ : DGFunctor C₂ C₂) :
    Hom ((P₁.twist T₁).boxtimes (P₂.twist T₂))
      ((P₁.boxtimes P₂).twist (dgFunctorTensor T₁ T₂)) where
  app a b := GComplex.Hom.id ((P₁.obj a.1 (T₁.obj b.1)).tensor (P₂.obj a.2 (T₂.obj b.2)))
  natural_right _ _ _ _ _ := rfl
  natural_left c d e g x := by
    rcases c with ⟨c₁, c₂⟩
    rcases d with ⟨d₁, d₂⟩
    rcases e with ⟨e₁, e₂⟩
    let lhs : (((C₁.Hom d₁ e₁).tensor (C₂.Hom d₂ e₂)).tensor
        ((P₁.obj c₁ (T₁.obj d₁)).tensor (P₂.obj c₂ (T₂.obj d₂)))).V →ₗ[k]
        ((P₁.obj c₁ (T₁.obj e₁)).tensor (P₂.obj c₂ (T₂.obj e₂))).V :=
      (boxtimesActHom ((P₁.twist T₁).left c₁) ((P₂.twist T₂).left c₂) (d₁, d₂) (e₁, e₂)).f
    let rhs : (((C₁.Hom d₁ e₁).tensor (C₂.Hom d₂ e₂)).tensor
        ((P₁.obj c₁ (T₁.obj d₁)).tensor (P₂.obj c₂ (T₂.obj d₂)))).V →ₗ[k]
        ((P₁.obj c₁ (T₁.obj e₁)).tensor (P₂.obj c₂ (T₂.obj e₂))).V :=
      (boxtimesActHom (P₁.left c₁) (P₂.left c₂) (T₁.obj d₁, T₂.obj d₂) (T₁.obj e₁, T₂.obj e₂)).f ∘ₗ
        TensorProduct.map ((T₁.map d₁ e₁).tensorMap (T₂.map d₂ e₂)).f LinearMap.id
    suffices h : lhs = rhs from LinearMap.congr_fun h (g ⊗ₜ[k] x)
    refine GComplex.tensor_hom_ext₂ (C₁.Hom d₁ e₁) (C₂.Hom d₂ e₂)
      (P₁.obj c₁ (T₁.obj d₁)) (P₂.obj c₂ (T₂.obj d₂))
      fun _ _ hg₂ qg₂ hx₁ qx₁ _ _ g₁ g₂ x₁ x₂ _ hg₂m hx₁m _ => ?_
    have hg₂T : (T₂.map d₂ e₂).f g₂ ∈ (C₂.Hom (T₂.obj d₂) (T₂.obj e₂)).deg hg₂ qg₂ :=
      (T₂.map d₂ e₂).deg_le hg₂ qg₂ hg₂m
    change (boxtimesActHom ((P₁.twist T₁).left c₁) ((P₂.twist T₂).left c₂) (d₁, d₂) (e₁, e₂)).f
        ((g₁ ⊗ₜ g₂) ⊗ₜ (x₁ ⊗ₜ x₂)) =
      (boxtimesActHom (P₁.left c₁) (P₂.left c₂) (T₁.obj d₁, T₂.obj d₂) (T₁.obj e₁, T₂.obj e₂)).f
        (((T₁.map d₁ e₁).f g₁ ⊗ₜ (T₂.map d₂ e₂).f g₂) ⊗ₜ (x₁ ⊗ₜ x₂))
    rw [boxtimesActHom_tmul ((P₁.twist T₁).left c₁) ((P₂.twist T₂).left c₂) (d₁, d₂) (e₁, e₂)
        g₁ x₂ hg₂m hx₁m,
      boxtimesActHom_tmul (P₁.left c₁) (P₂.left c₂) (T₁.obj d₁, T₂.obj d₂) (T₁.obj e₁, T₂.obj e₂)
        ((T₁.map d₁ e₁).f g₁) x₂ hg₂T hx₁m]
    rfl

/-- Inverse of `boxtimesTwistIso`. -/
def boxtimesTwistIsoInv {C₁ C₂ : DGCat k} (P₁ : Bimodule C₁ C₁) (P₂ : Bimodule C₂ C₂)
    (T₁ : DGFunctor C₁ C₁) (T₂ : DGFunctor C₂ C₂) :
    Hom ((P₁.boxtimes P₂).twist (dgFunctorTensor T₁ T₂))
      ((P₁.twist T₁).boxtimes (P₂.twist T₂)) where
  app a b := GComplex.Hom.id ((P₁.obj a.1 (T₁.obj b.1)).tensor (P₂.obj a.2 (T₂.obj b.2)))
  natural_right _ _ _ _ _ := rfl
  natural_left c d e g x := ((boxtimesTwistIso P₁ P₂ T₁ T₂).natural_left c d e g x).symm

/-- `boxtimesTwistIso` and `boxtimesTwistIsoInv` are strict mutual inverses. -/
theorem boxtimesTwistIso_inv {C₁ C₂ : DGCat k} (P₁ : Bimodule C₁ C₁) (P₂ : Bimodule C₂ C₂)
    (T₁ : DGFunctor C₁ C₁) (T₂ : DGFunctor C₂ C₂) :
    (boxtimesTwistIso P₁ P₂ T₁ T₂).comp (boxtimesTwistIsoInv P₁ P₂ T₁ T₂) =
        Hom.id ((P₁.boxtimes P₂).twist (dgFunctorTensor T₁ T₂)) ∧
      (boxtimesTwistIsoInv P₁ P₂ T₁ T₂).comp (boxtimesTwistIso P₁ P₂ T₁ T₂) =
        Hom.id ((P₁.twist T₁).boxtimes (P₂.twist T₂)) :=
  ⟨Hom.ext fun _ _ _ => rfl, Hom.ext fun _ _ _ => rfl⟩

end BimoduleTwistCalculus

section BarEndpointAndFirstFactor

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Parity transport for a first-factor map on a single bar layer. -/
theorem mapFirstLayerW_parity {M M' : C.RightModule}
    (g gs : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hs : ∀ c x, (M'.obj c).sgn (g c x) = gs c ((M.obj c).sgn x))
    (W : C.Obj → GComplex k) :
    (layerW M' W).sgn ∘ₗ mapFirstLayerW g W =
      mapFirstLayerW gs W ∘ₗ (layerW M W).sgn :=
  layerW_ext fun c m t => by
    simp only [LinearMap.comp_apply, mapFirstLayerW_gen, layerW_sgn_gen, hs]

/-- Parity transport for `barMapFirst` on the full two-sided bar complex. -/
theorem barMapFirst_parity {M M' : C.RightModule}
    (g gs : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hs : ∀ c x, (M'.obj c).sgn (g c x) = gs c ((M.obj c).sgn x))
    (L : C.LeftModule) :
    (barTensor M' L).sgn ∘ₗ barMapFirst g L =
      barMapFirst gs L ∘ₗ (barTensor M L).sgn :=
  barTensor_ext fun s x => by
    simp only [LinearMap.comp_apply, barMapFirst_incl, barTensor_sgn_layerIncl]
    exact congrArg (barLayerIncl M' L s) (LinearMap.congr_fun (mapFirstLayerW_parity g gs hs _) x)

/-- Twisted endpoint maps commute with first-factor maps up to first-factor parity transport. -/
theorem barMapFirst_barMapV_parity {M M' : C.RightModule} {L L' : C.LeftModule}
    (g gs : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hs : ∀ c x, (M'.obj c).sgn (g c x) = gs c ((M.obj c).sgn x))
    (f : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) :
    barMapV true M' (fun c => f c ∘ₗ (L.obj c).sgn) ∘ₗ barMapFirst g L =
      barMapFirst gs L' ∘ₗ barMapV true M (fun c => f c ∘ₗ (L.obj c).sgn) := by
  rw [barMapV_parity M' f, barMapV_parity M f, LinearMap.comp_assoc,
    barMapFirst_parity g gs hs L, ← LinearMap.comp_assoc,
    ← barMapFirst_barMapV gs f, LinearMap.comp_assoc]

/-- First-factor and final-factor linear lifts commute on untwisted families. -/
theorem barMapFirstLinear_barMapLinear_comm {M M' : C.RightModule} {L L' : C.LeftModule}
    (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (f : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) :
    barMapFirstLinear M M' L' g ∘ₗ barMapLinear false M L L' f =
      barMapLinear false M' L L' f ∘ₗ barMapFirstLinear M M' L g :=
  barMapFirst_barMapV g f

/-- Degree-zero first-factor chain maps commuting with the right action assemble into a chain map
on `barTensor M L` agreeing identically with `barMapRight`. -/
def barMapFirstHom {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule) :
    GComplex.Hom (barTensor M L) (barTensor M' L) where
  f := barMapFirst (fun c => (φ.app c).f) L
  comm := by
    have h := barMapFirst_d (M := M) (M' := M')
      (fun c => (φ.app c).f) (fun _ => 0) (fun c => (φ.app c).f)
      (fun c x => by
        simp only [LinearMap.zero_apply, zero_add]
        exact ((φ.app c).comm_apply x).symm)
      (fun c x => ((φ.app c).sgn_apply x).symm)
      (fun a b x f => φ.natural a b f x) L
    rw [show barMapFirst (M := M) (M' := M') (fun _ => 0) L = 0 from
      (barMapFirstLinear M M' L).map_zero, zero_add] at h
    exact h.symm
  deg_le h q x hx := by
    have h1 := barMapFirst_bideg 0 0 (fun c => (φ.app c).f)
      (fun c h' q' y hy => by
        rw [zero_add, zero_add]
        exact (φ.app c).deg_le h' q' hy) L h q x hx
    rw [zero_add, zero_add] at h1
    exact h1

/-- `barMapFirstHom` coincides strictly with `barMapRight`. -/
theorem barMapFirstHom_eq_barMapRight {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule) :
    barMapFirstHom φ L = barMapRight φ L :=
  GComplex.Hom.ext (barMapRight_f_eq_barMapFirst φ L).symm

/-- An odd right-module chain homotopy between `φ, ψ : M.Hom M'` lifts via `barMapFirst` to a
chain homotopy between `barMapRight φ L` and `barMapRight ψ L`. -/
theorem barMapRight_homotopy {M M' : C.RightModule} {φ ψ : M.Hom M'}
    (h : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hd : ∀ c x, (M'.obj c).d (h c x) + h c ((M.obj c).d x) = (φ.app c).f x - (ψ.app c).f x)
    (hs : ∀ c x, (M'.obj c).sgn (h c x) = -h c ((M.obj c).sgn x))
    (hn : ∀ a b (x : (M.obj b).V) (f : (C.Hom a b).V),
      h a (M.actR a b x f) = M'.actR a b (h b x) f)
    (L : C.LeftModule) (x : (barTensor M L).V) :
    (barTensor M' L).d (barMapFirst h L x) + barMapFirst h L ((barTensor M L).d x) =
      (barMapRight φ L).f x - (barMapRight ψ L).f x := by
  have hbar := barMapFirst_d (M := M) (M' := M') h
    (fun c => (φ.app c).f - (ψ.app c).f) (-h)
    (fun c y => by
      change (M'.obj c).d (h c y) = ((φ.app c).f y - (ψ.app c).f y) + -h c ((M.obj c).d y)
      exact eq_add_neg_of_add_eq (hd c y))
    (fun c y => hs c y)
    (fun a b y f => by
      change -(h a (M.actR a b y f)) = M'.actR a b (-(h b y)) f
      rw [hn, map_neg, LinearMap.neg_apply]) L
  have hx := LinearMap.congr_fun hbar x
  have hneg : barMapFirst (-h) L = -barMapFirst h L := by
    simpa only [neg_one_smul] using barMapFirst_smul (M := M) (M' := M') (-1 : k) h L
  have hsub : barMapFirst (fun c => (φ.app c).f - (ψ.app c).f) L =
      (barMapRight φ L).f - (barMapRight ψ L).f := by
    rw [barMapRight_f_eq_barMapFirst, barMapRight_f_eq_barMapFirst]
    have hfun : (fun c => (φ.app c).f - (ψ.app c).f) =
        (fun c => (φ.app c).f) + (-1 : k) • (fun c => (ψ.app c).f) := by
      funext c
      ext y
      simp [sub_eq_add_neg]
    rw [hfun, barMapFirst_add, barMapFirst_smul, neg_one_smul, sub_eq_add_neg]
  rw [hneg, hsub] at hx
  change (barTensor M' L).d (barMapFirst h L x) =
    ((barMapRight φ L).f x - (barMapRight ψ L).f x) + -(barMapFirst h L ((barTensor M L).d x))
      at hx
  rw [hx]
  abel

/-- Homotopic right-module morphisms induce equal maps on two-sided bar cohomology. -/
theorem barMapRight_mapH_eq_of_homotopy {M M' : C.RightModule} {φ ψ : M.Hom M'}
    (h : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hd : ∀ c x, (M'.obj c).d (h c x) + h c ((M.obj c).d x) = (φ.app c).f x - (ψ.app c).f x)
    (hs : ∀ c x, (M'.obj c).sgn (h c x) = -h c ((M.obj c).sgn x))
    (hn : ∀ a b (x : (M.obj b).V) (f : (C.Hom a b).V),
      h a (M.actR a b x f) = M'.actR a b (h b x) f)
    (L : C.LeftModule) (ξ : (barTensor M L).H) :
    (barMapRight φ L).mapH ξ = (barMapRight ψ L).mapH ξ :=
  mapH_eq_of_homotopy (barMapFirst h L) (barMapRight_homotopy h hd hs hn L) ξ

/-- Expressing `Bimodule.tensorMap` explicitly through `barMapFirst` and `barMapLinear`. -/
theorem tensorMap_eq_barMapFirst_comp_barMapLinear {D E : DGCat k}
    {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q') (c : C.Obj) (e : E.Obj) :
    (Bimodule.tensorMap φ ψ c e).f =
      barMapFirst (fun d => (ψ.app d e).f) (P'.left c) ∘ₗ
        barMapLinear false (Q.right e) (P.left c) (P'.left c) (fun d => (φ.app c d).f) := by
  change (barMapRight (ψ.right e) (P'.left c)).f ∘ₗ (barMap (Q.right e) (φ.left c)).f = _
  rw [barMapRight_f_eq_barMapFirst]
  rfl

end BarEndpointAndFirstFactor

section BarFirstConeIsomorphism

variable {k : Type} [CommRing k] {C : DGCat k} {M N : C.RightModule}

set_option allowUnsafeReducibility true in
attribute [local reducible] RightModule.cone

/-- Explicit first-factor cone projection onto `barTensor M L`. -/
def barConeProjFirst (φ : M.Hom N) (L : C.LeftModule) :
    (barTensor (RightModule.cone φ) L).V →ₗ[k] (barTensor M L).V :=
  barMapFirst (fun c => LinearMap.fst k (M.obj c).V (N.obj c).V) L

/-- Explicit second-factor cone projection onto `barTensor N L`. -/
def barConeProjSecond (φ : M.Hom N) (L : C.LeftModule) :
    (barTensor (RightModule.cone φ) L).V →ₗ[k] (barTensor N L).V :=
  barMapFirst (fun c => LinearMap.snd k (M.obj c).V (N.obj c).V) L

/-- Explicit first-factor cone inclusion from `barTensor M L`. -/
def barConeInclFirst (φ : M.Hom N) (L : C.LeftModule) :
    (barTensor M L).V →ₗ[k] (barTensor (RightModule.cone φ) L).V :=
  barMapFirst (fun c => LinearMap.inl k (M.obj c).V (N.obj c).V) L

/-- Explicit second-factor cone inclusion from `barTensor N L`. -/
def barConeInclSecond (φ : M.Hom N) (L : C.LeftModule) :
    (barTensor N L).V →ₗ[k] (barTensor (RightModule.cone φ) L).V :=
  barMapFirst (fun c => LinearMap.inr k (M.obj c).V (N.obj c).V) L

private theorem barConeProjFirst_d (φ : M.Hom N) (L : C.LeftModule)
    (x : (barTensor (RightModule.cone φ) L).V) :
    barConeProjFirst φ L ((barTensor (RightModule.cone φ) L).d x) =
      -(barTensor M L).d (barConeProjFirst φ L x) := by
  have h := barMapFirst_d (M := RightModule.cone φ) (M' := M)
    (fun c => LinearMap.fst k (M.obj c).V (N.obj c).V) (fun _ => 0)
    (-(fun c => LinearMap.fst k (M.obj c).V (N.obj c).V))
    (fun c p => by
      change (M.obj c).d p.1 = 0 + -((GComplex.cone (φ.app c)).d p).1
      rw [GComplex.cone_d_apply (φ.app c) p.1 p.2, zero_add, neg_neg])
    (fun c p => by
      change (M.obj c).sgn p.1 = -((GComplex.cone (φ.app c)).sgn p).1
      rw [GComplex.cone_sgn_apply (φ.app c) p.1 p.2, neg_neg])
    (fun a b p f => by
      change -(M.actR a b p.1 f) = M.actR a b (-p.1) f
      rw [map_neg, LinearMap.neg_apply]) L
  have hx := LinearMap.congr_fun h x
  rw [show barMapFirst (-(fun c => LinearMap.fst k (M.obj c).V (N.obj c).V)) L =
      -barConeProjFirst φ L by
    simpa only [barConeProjFirst, neg_one_smul] using
      barMapFirst_smul (M := RightModule.cone φ) (M' := M) (-1 : k)
        (fun c => LinearMap.fst k (M.obj c).V (N.obj c).V) L] at hx
  rw [show barMapFirst (M := RightModule.cone φ) (M' := M) (fun _ => 0) L = 0 from
    (barMapFirstLinear (RightModule.cone φ) M L).map_zero] at hx
  simp only [zero_add, LinearMap.comp_apply, LinearMap.neg_apply] at hx
  change (barTensor M L).d (barConeProjFirst φ L x) =
    -barConeProjFirst φ L ((barTensor (RightModule.cone φ) L).d x) at hx
  rw [hx, neg_neg]

private theorem barConeProjSecond_d (φ : M.Hom N) (L : C.LeftModule)
    (x : (barTensor (RightModule.cone φ) L).V) :
    barConeProjSecond φ L ((barTensor (RightModule.cone φ) L).d x) =
      (barMapRight φ L).f (barConeProjFirst φ L x) +
        (barTensor N L).d (barConeProjSecond φ L x) := by
  let g : (c : C.Obj) → ((RightModule.cone φ).obj c).V →ₗ[k] (N.obj c).V :=
    fun c => LinearMap.snd k (M.obj c).V (N.obj c).V
  let e : (c : C.Obj) → ((RightModule.cone φ).obj c).V →ₗ[k] (N.obj c).V :=
    fun c => (φ.app c).f ∘ₗ LinearMap.fst k (M.obj c).V (N.obj c).V
  have h := barMapFirst_d (M := RightModule.cone φ) (M' := N) g (-e) g
    (fun c p => by
      change (N.obj c).d p.2 = -(φ.app c).f p.1 + ((GComplex.cone (φ.app c)).d p).2
      rw [GComplex.cone_d_apply (φ.app c) p.1 p.2, ← add_assoc, neg_add_cancel, zero_add])
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) L
  have hx := LinearMap.congr_fun h x
  rw [barMapRight_f_eq_barMapFirst]
  have he : barMapFirst e L =
      barMapFirst (fun c => (φ.app c).f) L ∘ₗ barConeProjFirst φ L :=
    (barMapFirst_comp _ _ L).symm
  rw [show barMapFirst (-e) L = -barMapFirst e L by
    simpa only [neg_one_smul] using barMapFirst_smul (-1 : k) e L, he] at hx
  change (barTensor N L).d (barConeProjSecond φ L x) =
    -barMapFirst (fun c => (φ.app c).f) L (barConeProjFirst φ L x) +
      barConeProjSecond φ L ((barTensor (RightModule.cone φ) L).d x) at hx
  rw [hx, add_neg_cancel_left]

/-- Strict bigraded chain map identifying `barTensor (RightModule.cone φ) L` with
`GComplex.cone (barMapRight φ L)`. -/
def barRightConeEquiv (φ : M.Hom N) (L : C.LeftModule) :
    GComplex.Hom (barTensor (RightModule.cone φ) L) (GComplex.cone (barMapRight φ L)) where
  f := (barConeProjFirst φ L).prod (barConeProjSecond φ L)
  comm := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.prod_apply,
      GComplex.cone_d_apply]
    exact Prod.ext (barConeProjFirst_d φ L x) (barConeProjSecond_d φ L x)
  deg_le h q x hx := by
    refine ⟨?_, ?_⟩
    · have h1 := barMapFirst_bideg (M := RightModule.cone φ) (M' := M) 1 0
        (fun c => LinearMap.fst k (M.obj c).V (N.obj c).V)
        (fun c h' q' p hp => by
          change p.1 ∈ (M.obj c).deg (1 + h') (0 + q')
          rw [add_comm 1 h', zero_add]
          exact hp.1) L h q x hx
      rw [add_comm 1 h, zero_add] at h1
      exact h1
    · have h2 := barMapFirst_bideg (M := RightModule.cone φ) (M' := N) 0 0
        (fun c => LinearMap.snd k (M.obj c).V (N.obj c).V)
        (fun c h' q' p hp => by
          change p.2 ∈ (N.obj c).deg (0 + h') (0 + q')
          rw [zero_add, zero_add]
          exact hp.2) L h q x hx
      rw [zero_add, zero_add] at h2
      exact h2

private theorem barMapFirst_zero_local {M' N' : C.RightModule} (L : C.LeftModule) :
    barMapFirst (M := M') (M' := N') (fun _ => 0) L = 0 :=
  (barMapFirstLinear M' N' L).map_zero

/-- Left inverse relation between `barRightConeEquiv` and its inclusion components. -/
theorem barConeProj_incl (φ : M.Hom N) (L : C.LeftModule)
    (x : (barTensor M L).V) (y : (barTensor N L).V) :
    (barRightConeEquiv φ L).f (barConeInclFirst φ L x + barConeInclSecond φ L y) = (x, y) := by
  refine Prod.ext ?_ ?_
  · change barConeProjFirst φ L (barConeInclFirst φ L x + barConeInclSecond φ L y) = x
    simp only [barConeProjFirst, barConeInclFirst, barConeInclSecond, map_add,
      ← LinearMap.comp_apply, barMapFirst_comp, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
      barMapFirst_id, barMapFirst_zero_local, LinearMap.id_apply, LinearMap.zero_apply, add_zero]
  · change barConeProjSecond φ L (barConeInclFirst φ L x + barConeInclSecond φ L y) = y
    simp only [barConeProjSecond, barConeInclFirst, barConeInclSecond, map_add,
      ← LinearMap.comp_apply, barMapFirst_comp, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr,
      barMapFirst_id, barMapFirst_zero_local, LinearMap.id_apply, LinearMap.zero_apply, zero_add]

/-- Right inverse relation between `barRightConeEquiv` and its inclusion components. -/
theorem barConeIncl_proj (φ : M.Hom N) (L : C.LeftModule)
    (z : (barTensor (RightModule.cone φ) L).V) :
    barConeInclFirst φ L (barConeProjFirst φ L z) +
      barConeInclSecond φ L (barConeProjSecond φ L z) = z := by
  change (barConeInclFirst φ L ∘ₗ barConeProjFirst φ L +
    barConeInclSecond φ L ∘ₗ barConeProjSecond φ L) z = z
  rw [barConeInclFirst, barConeInclSecond, barConeProjFirst, barConeProjSecond,
    barMapFirst_comp, barMapFirst_comp, ← barMapFirst_add]
  have hid : (fun c => LinearMap.inl k (M.obj c).V (N.obj c).V ∘ₗ
        LinearMap.fst k (M.obj c).V (N.obj c).V) +
      (fun c => LinearMap.inr k (M.obj c).V (N.obj c).V ∘ₗ
        LinearMap.snd k (M.obj c).V (N.obj c).V) =
      (fun c => LinearMap.id (R := k) (M := ((RightModule.cone φ).obj c).V)) := by
    funext c
    apply LinearMap.ext
    intro p
    simp [RightModule.cone]
  rw [hid, barMapFirst_id, LinearMap.id_apply]

/-- Strict bigraded chain inverse to `barRightConeEquiv`. -/
def barRightConeEquivInv (φ : M.Hom N) (L : C.LeftModule) :
    GComplex.Hom (GComplex.cone (barMapRight φ L)) (barTensor (RightModule.cone φ) L) where
  f := barConeInclFirst φ L ∘ₗ LinearMap.fst k (barTensor M L).V (barTensor N L).V +
    barConeInclSecond φ L ∘ₗ LinearMap.snd k (barTensor M L).V (barTensor N L).V
  comm := LinearMap.ext fun p => by
    let u := barConeInclFirst φ L p.1 + barConeInclSecond φ L p.2
    have hu : (barRightConeEquiv φ L).f u = p := barConeProj_incl φ L p.1 p.2
    have hcomm := (barRightConeEquiv φ L).comm_apply u
    rw [hu] at hcomm
    have h1 := congrArg
      (fun q : (GComplex.cone (barMapRight φ L)).V =>
        barConeInclFirst φ L q.1 + barConeInclSecond φ L q.2) hcomm
    exact h1.symm.trans (barConeIncl_proj φ L ((barTensor (RightModule.cone φ) L).d u))
  deg_le h q p hp := by
    change barConeInclFirst φ L p.1 + barConeInclSecond φ L p.2 ∈
      (barTensor (RightModule.cone φ) L).deg h q
    refine add_mem ?_ ?_
    · have h1 := barMapFirst_bideg (M := M) (M' := RightModule.cone φ) (-1) 0
        (fun c => LinearMap.inl k (M.obj c).V (N.obj c).V)
        (fun c h' q' m hm => by
          refine ⟨?_, ?_⟩
          · change m ∈ (M.obj c).deg ((-1 + h') + 1) (0 + q')
            have hh : (-1 + h') + 1 = h' := by omega
            have hq' : (0 : ℤ) + q' = q' := zero_add q'
            rw [hh, hq']
            exact hm
          · exact zero_mem _) L (h + 1) q p.1 hp.1
      have hh : -1 + (h + 1) = h := by omega
      have hq' : (0 : ℤ) + q = q := zero_add q
      rwa [hh, hq'] at h1
    · have h2 := barMapFirst_bideg (M := N) (M' := RightModule.cone φ) 0 0
        (fun c => LinearMap.inr k (M.obj c).V (N.obj c).V)
        (fun c h' q' n hn => ⟨zero_mem _, by
          change n ∈ (N.obj c).deg (0 + h') (0 + q')
          rw [zero_add, zero_add]
          exact hn⟩) L h q p.2 hp.2
      rw [zero_add, zero_add] at h2
      exact h2

/-- `barRightConeEquiv` and `barRightConeEquivInv` are strict two-sided chain inverses. -/
theorem barRightConeEquiv_inv (φ : M.Hom N) (L : C.LeftModule) :
    (barRightConeEquiv φ L).comp (barRightConeEquivInv φ L) =
        GComplex.Hom.id (GComplex.cone (barMapRight φ L)) ∧
      (barRightConeEquivInv φ L).comp (barRightConeEquiv φ L) =
        GComplex.Hom.id (barTensor (RightModule.cone φ) L) :=
  ⟨GComplex.Hom.ext (LinearMap.ext fun p => barConeProj_incl φ L p.1 p.2),
   GComplex.Hom.ext (LinearMap.ext fun z => barConeIncl_proj φ L z)⟩

/-- Exact acyclicity equivalence between the bar of a right-module cone and the cone of
`barMapRight`. -/
theorem barTensor_cone_acyclic_iff (φ : M.Hom N) (L : C.LeftModule) :
    (barTensor (RightModule.cone φ) L).Acyclic ↔ (GComplex.cone (barMapRight φ L)).Acyclic :=
  acyclic_iff_of_chainIso (barRightConeEquiv φ L) (barRightConeEquivInv φ L)
    (fun p => barConeProj_incl φ L p.1 p.2) (barConeIncl_proj φ L)

/-- Cohort cohomology equivalence induced by `barMapRight` whenever the right-module cone tests
acyclically against `L`. -/
def barMapRightHEquivOfCone (φ : M.Hom N) (L : C.LeftModule)
    (hc : (barTensor (RightModule.cone φ) L).Acyclic) :
    (barTensor M L).H ≃ₗ[k] (barTensor N L).H :=
  hEquivOfQuasiIso (barMapRight φ L) (barMapRight_quasiIso_of_cone φ L hc)

/-- Bimodule-level first-factor cone criterion: if every right-module slice cone of `ψ` tests
acyclically against every left-module slice of `P`, then `(Hom.id P).tensor ψ` is an objectwise
quasi-isomorphism. -/
theorem id_tensor_quasiIso_of_cone {D E : DGCat k} (P : Bimodule C D) {Q Q' : Bimodule D E}
    (ψ : Bimodule.Hom Q Q')
    (hc : ∀ c e, (barTensor (RightModule.cone (ψ.right e)) (P.left c)).Acyclic)
    (c : C.Obj) (e : E.Obj) :
    (((Bimodule.Hom.id P).tensor ψ).app c e).QuasiIso := by
  have hq := barMapRight_quasiIso_of_cone (ψ.right e) (P.left c) (hc c e)
  refine (quasiIso_iff_of_mapH_eq (g := barMapRight (ψ.right e) (P.left c)) ?_).2 hq
  refine mapH_eq_of_f_eq fun x => ?_
  change (barMapRight (ψ.right e) (P.left c)).f
    ((barMap (Q.right e) ((Bimodule.Hom.id P).left c)).f x) = _
  exact congrArg (barMapRight (ψ.right e) (P.left c)).f
    (barMapV_id (Q.right e) (L := P.left c) x)

/-- Bundled Section-1 package unifying strict dg bimodules, twists, first/endpoint bar lifts,
and the first-factor cone isomorphism. -/
structure StrictBimoduleBarConePackage (C D : DGCat k) where
  /-- Source bimodule. -/
  P : Bimodule C D
  /-- Target bimodule. -/
  Q : Bimodule C D
  /-- Strict bimodule morphism `P → Q`. -/
  φ : Bimodule.Hom P Q
  /-- Target-side cone isomorphism at every `(d, L)`. -/
  coneIso : ∀ (d : D.Obj) (L : C.LeftModule),
    GComplex.Hom (barTensor (RightModule.cone (φ.right d)) L)
      (GComplex.cone (barMapRight (φ.right d) L))
  /-- Inverse of the target-side cone isomorphism. -/
  coneIsoInv : ∀ (d : D.Obj) (L : C.LeftModule),
    GComplex.Hom (GComplex.cone (barMapRight (φ.right d) L))
      (barTensor (RightModule.cone (φ.right d)) L)
  /-- Two-sided inverse law for `coneIso` and `coneIsoInv`. -/
  coneIso_inv : ∀ (d : D.Obj) (L : C.LeftModule),
    (coneIso d L).comp (coneIsoInv d L) =
      GComplex.Hom.id (GComplex.cone (barMapRight (φ.right d) L)) ∧
    (coneIsoInv d L).comp (coneIso d L) =
      GComplex.Hom.id (barTensor (RightModule.cone (φ.right d)) L)
  /-- Acyclicity descent to quasi-isomorphism for `barMapRight (φ.right d) L`. -/
  quasiIso_of_cone : ∀ (d : D.Obj) (L : C.LeftModule),
    (barTensor (RightModule.cone (φ.right d)) L).Acyclic →
      (barMapRight (φ.right d) L).QuasiIso

/-- Canonical construction of `StrictBimoduleBarConePackage` from any strict bimodule morphism. -/
def StrictBimoduleBarConePackage.ofHom {C D : DGCat k} {P Q : Bimodule C D}
    (φ : Bimodule.Hom P Q) : StrictBimoduleBarConePackage C D where
  P := P
  Q := Q
  φ := φ
  coneIso d L := barRightConeEquiv (φ.right d) L
  coneIsoInv d L := barRightConeEquivInv (φ.right d) L
  coneIso_inv d L := barRightConeEquiv_inv (φ.right d) L
  quasiIso_of_cone d L hc := barMapRight_quasiIso_of_cone (φ.right d) L hc

end BarFirstConeIsomorphism

/-! ## 2. Left/Right Bar Units, Unit Equivalences & Mac Lane Unit Triangles -/

section BarUnitRetractsAndTwists

variable {k : Type} [CommRing k] {A C D E : DGCat k}

/-- Objectwise chain section of the left bar unit `leftUnit P c d`, inserting `id_c` at
length 0. -/
def leftUnitSection (P : Bimodule C D) (c : C.Obj) (d : D.Obj) :
    GComplex.Hom (P.obj c d) (tensorObj (diagonal C) P c d) :=
  yonedaUnit (P.right d) c

/-- Objectwise chain section of the right bar unit `rightUnit P c d`, inserting `id_d` at
length 0. -/
def rightUnitSection (P : Bimodule C D) (c : C.Obj) (d : D.Obj) :
    GComplex.Hom (P.obj c d) (tensorObj P (diagonal D) c d) :=
  coyonedaUnit (P.left c) d

/-- Left bar unit retracts its length-zero section strictly on chains. -/
theorem leftUnit_section_retract (P : Bimodule C D) (c : C.Obj) (d : D.Obj)
    (x : (P.obj c d).V) :
    ((leftUnitHom P).app c d).f ((leftUnitSection P c d).f x) = x :=
  yonedaAug_unit (P.right d) c x

/-- Explicit contracting homotopy witnessing `leftUnitSection ∘ leftUnitHom ≃ id`. -/
theorem leftUnit_section_contract (P : Bimodule C D) (c : C.Obj) (d : D.Obj)
    (x : (tensorObj (diagonal C) P c d).V) :
    (barTensor (P.right d) (C.yoneda c)).d (yonedaK (P.right d) c x) +
      yonedaK (P.right d) c ((barTensor (P.right d) (C.yoneda c)).d x) =
        x - (leftUnitSection P c d).f (((leftUnitHom P).app c d).f x) :=
  yonedaK_spec (P.right d) c x

/-- Right bar unit retracts its length-zero section strictly on chains. -/
theorem rightUnit_section_retract (P : Bimodule C D) (c : C.Obj) (d : D.Obj)
    (x : (P.obj c d).V) :
    ((rightUnitHom P).app c d).f ((rightUnitSection P c d).f x) = x :=
  coyonedaAug_unit (P.left c) d x

/-- Explicit contracting homotopy witnessing `rightUnitSection ∘ rightUnitHom ≃ id`. -/
theorem rightUnit_section_contract (P : Bimodule C D) (c : C.Obj) (d : D.Obj)
    (x : (tensorObj P (diagonal D) c d).V) :
    (barTensor (D.coyoneda d) (P.left c)).d (coyonedaK (P.left c) d x) +
      coyonedaK (P.left c) d ((barTensor (D.coyoneda d) (P.left c)).d x) =
        x - (rightUnitSection P c d).f (((rightUnitHom P).app c d).f x) :=
  coyonedaK_spec (P.left c) d x

/-- Canonical cohomology equivalence induced by the left bar unit, with explicit inverse
`(leftUnitSection P c d).mapH`. -/
def leftUnitHEquiv (P : Bimodule C D) (c : C.Obj) (d : D.Obj) :
    (tensorObj (diagonal C) P c d).H ≃ₗ[k] (P.obj c d).H :=
  hEquivOfRetract ((leftUnitHom P).app c d) (leftUnitSection P c d) (yonedaK (P.right d) c)
    (leftUnit_section_retract P c d) (leftUnit_section_contract P c d)

/-- Canonical cohomology equivalence induced by the right bar unit, with explicit inverse
`(rightUnitSection P c d).mapH`. -/
def rightUnitHEquiv (P : Bimodule C D) (c : C.Obj) (d : D.Obj) :
    (tensorObj P (diagonal D) c d).H ≃ₗ[k] (P.obj c d).H :=
  hEquivOfRetract ((rightUnitHom P).app c d) (rightUnitSection P c d) (coyonedaK (P.left c) d)
    (rightUnit_section_retract P c d) (rightUnit_section_contract P c d)

/-- On a length-zero cut input, the left bar unit computes the right `C`-action. -/
theorem leftUnitHom_pair (P : Bimodule C D) (c a : C.Obj) (d : D.Obj)
    (p : (P.obj a d).V) (f : (C.Hom c a).V) :
    ((leftUnitHom P).app c d).f ((barPair (P.right d) ((diagonal C).left c) a).f (p ⊗ₜ f)) =
      (P.right d).actR c a p f :=
  (yonedaAugV_incl (P.right d) c 0 _).trans (yonedaAug0_gen (P.right d) c a p f)

/-- For the diagonal bimodule, left and right bar units induce identical cohomology maps. -/
theorem diagonal_leftUnit_eq_rightUnit_mapH (C : DGCat k) (a b : C.Obj)
    (ξ : (tensorObj (diagonal C) (diagonal C) a b).H) :
    ((leftUnitHom (diagonal C)).app a b).mapH ξ =
      ((rightUnitHom (diagonal C)).app a b).mapH ξ := by
  rw [diagonal_leftUnitHom_eq_rightUnitHom C]

/-- Target restriction commutes strictly with left-unit bar composition `(diagonal C).tensor -`
on underlying objects and morphisms. -/
def leftUnitRestrictTargetIso (P : Bimodule C D) (F : DGFunctor E D) :
    Bimodule.Hom ((diagonal C).tensor (P.restrictTarget F))
      (((diagonal C).tensor P).restrictTarget F) where
  app c e := GComplex.Hom.id (tensorObj (diagonal C) P c (F.obj e))
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Inverse of `leftUnitRestrictTargetIso`. -/
def leftUnitRestrictTargetIsoInv (P : Bimodule C D) (F : DGFunctor E D) :
    Bimodule.Hom (((diagonal C).tensor P).restrictTarget F)
      ((diagonal C).tensor (P.restrictTarget F)) where
  app c e := GComplex.Hom.id (tensorObj (diagonal C) P c (F.obj e))
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- The left bar unit commutes strictly with target restriction along any dg functor `F`. -/
theorem leftUnitHom_restrictTarget (P : Bimodule C D) (F : DGFunctor E D) :
    ((leftUnitHom P).restrictTarget F).comp (leftUnitRestrictTargetIso P F) =
      leftUnitHom (P.restrictTarget F) :=
  Hom.ext fun _ _ _ => rfl

/-- Twisting a bimodule along an endofunctor `T` commutes strictly with `leftUnitHom`. -/
theorem leftUnitHom_twist (P : Bimodule C C) (T : DGFunctor C C) :
    (twistHom (leftUnitHom P) T).comp (leftUnitRestrictTargetIso P T) =
      leftUnitHom (P.twist T) :=
  leftUnitHom_restrictTarget P T

/-- Source restriction commutes strictly with right-unit bar composition `-.tensor (diagonal D)`. -/
def rightUnitRestrictSourceIso (P : Bimodule C D) (F : DGFunctor A C) :
    Bimodule.Hom ((P.restrictSource F).tensor (diagonal D))
      ((P.tensor (diagonal D)).restrictSource F) where
  app a d := GComplex.Hom.id (tensorObj P (diagonal D) (F.obj a) d)
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Inverse of `rightUnitRestrictSourceIso`. -/
def rightUnitRestrictSourceIsoInv (P : Bimodule C D) (F : DGFunctor A C) :
    Bimodule.Hom ((P.tensor (diagonal D)).restrictSource F)
      ((P.restrictSource F).tensor (diagonal D)) where
  app a d := GComplex.Hom.id (tensorObj P (diagonal D) (F.obj a) d)
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- The right bar unit commutes strictly with source restriction along any dg functor `F`. -/
theorem rightUnitHom_restrictSource (P : Bimodule C D) (F : DGFunctor A C) :
    ((rightUnitHom P).restrictSource F).comp (rightUnitRestrictSourceIso P F) =
      rightUnitHom (P.restrictSource F) :=
  Hom.ext fun _ _ _ => rfl

end BarUnitRetractsAndTwists

section BarUnitEquivalencesAndTriangles

variable {k : Type} [CommRing k] {C D E F : DGCat k}

/-- Cohomology equivalence for the middle left-unit evaluation `P ⊗ (Δ_D ⊗ Q) → P ⊗ Q`. -/
def idTensorLeftUnitHEquiv (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) (e : E.Obj) :
    (tensorObj P ((diagonal D).tensor Q) c e).H ≃ₗ[k] (tensorObj P Q c e).H :=
  hEquivOfQuasiIso (((Hom.id P).tensor (leftUnitHom Q)).app c e)
    (id_tensor_leftUnitHom_quasiIso P Q c e)

/-- Cohomology equivalence for the middle right-unit evaluation `(P ⊗ Δ_D) ⊗ Q → P ⊗ Q`. -/
def rightUnitTensorIdHEquiv (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) (e : E.Obj) :
    (tensorObj (P.tensor (diagonal D)) Q c e).H ≃ₗ[k] (tensorObj P Q c e).H :=
  hEquivOfQuasiIso (((rightUnitHom P).tensor (Hom.id Q)).app c e)
    (rightUnitHom_tensor_id_quasiIso P Q c e)

/-- Cohomology equivalence induced by the inverse bar associator. -/
def associatorInvHEquiv (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) :
    (tensorObj P (Q.tensor R) c f).H ≃ₗ[k] (tensorObj (P.tensor Q) R c f).H :=
  hEquivOfQuasiIso ((associatorInvHom P Q R).app c f)
    (barAssocInv_quasiIso P Q R c f)

/-- Cohomology equivalence induced by the forward bar associator. -/
def associatorHEquiv (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) :
    (tensorObj (P.tensor Q) R c f).H ≃ₗ[k] (tensorObj P (Q.tensor R) c f).H :=
  (associatorInvHEquiv P Q R c f).symm

private theorem unitLater_twice_local (P : Bimodule C D) (Q : Bimodule D E) :
    ((Hom.id P).tensor (leftUnitHom Q)).comp
        ((Hom.id P).tensor ((Hom.id (diagonal D)).tensor (leftUnitHom Q))) =
      ((Hom.id P).tensor (leftUnitHom Q)).comp
        ((Hom.id P).tensor (leftUnitHom ((diagonal D).tensor Q))) := by
  rw [Hom.tensor_comp, Hom.tensor_comp]
  exact congrArg ((Hom.id P).tensor) (leftUnitHom_natural (leftUnitHom Q))

private theorem unitInterchange_local (P : Bimodule C D) (Q : Bimodule D E) :
    (((rightUnitHom P).tensor (Hom.id Q)).comp (associatorInvHom P (diagonal D) Q)).comp
        ((Hom.id P).tensor ((Hom.id (diagonal D)).tensor (leftUnitHom Q))) =
      ((Hom.id P).tensor (leftUnitHom Q)).comp
        (((rightUnitHom P).tensor (Hom.id ((diagonal D).tensor Q))).comp
          (associatorInvHom P (diagonal D) ((diagonal D).tensor Q))) := by
  rw [Hom.comp_assoc, associatorInvHom_natural, ← Hom.comp_assoc, ← Hom.comp_assoc,
    Hom.tensor_comp, Hom.tensor_comp]
  simp only [Hom.tensor_id, Hom.comp_id, Hom.id_comp]

private theorem unitEarlier_twice_local (P : Bimodule C D) (Q : Bimodule D E) :
    (((rightUnitHom P).tensor (Hom.id Q)).comp (associatorInvHom P (diagonal D) Q)).comp
        (((rightUnitHom P).tensor (Hom.id ((diagonal D).tensor Q))).comp
          (associatorInvHom P (diagonal D) ((diagonal D).tensor Q))) =
      (((rightUnitHom P).tensor (Hom.id Q)).comp (associatorInvHom P (diagonal D) Q)).comp
        ((Hom.id P).tensor (leftUnitHom ((diagonal D).tensor Q))) := by
  let I := diagonal D
  let r := rightUnitHom P
  let q := Hom.id Q
  have hnat := associatorInvHom_natural r (Hom.id I) q
  rw [Hom.tensor_id] at hnat
  have hp :
      ((r.comp (r.tensor (Hom.id I))).tensor q).comp ((associatorInvHom P I I).tensor q) =
        (r.tensor q).comp (((Hom.id P).tensor (rightUnitHom I)).tensor q) := by
    simp only [Hom.tensor_comp]
    rw [rightUnitHom_natural r, Hom.comp_assoc, rightUnitHom_tensor]
  calc
    ((r.tensor q).comp (associatorInvHom P I Q)).comp
          ((r.tensor (Hom.id (I.tensor Q))).comp (associatorInvHom P I (I.tensor Q))) =
        ((r.comp (r.tensor (Hom.id I))).tensor q).comp
          ((associatorInvHom (P.tensor I) I Q).comp (associatorInvHom P I (I.tensor Q))) := by
      rw [Hom.comp_assoc, ← Hom.comp_assoc (associatorInvHom P I Q), hnat, Hom.comp_assoc,
        ← Hom.comp_assoc (r.tensor q), Hom.tensor_comp, Hom.id_comp]
    _ = ((r.tensor q).comp (associatorInvHom P I Q)).comp
          ((Hom.id P).tensor (leftUnitHom (I.tensor Q))) := by
      rw [associatorInvHom_pentagon P I I Q,
        ← Hom.comp_assoc _ ((associatorInvHom P I I).tensor q), hp, Hom.comp_assoc,
        ← Hom.comp_assoc (((Hom.id P).tensor (rightUnitHom I)).tensor q),
        ← associatorInvHom_natural (Hom.id P) (rightUnitHom I) q,
        ← diagonal_leftUnitHom_eq_rightUnitHom, Hom.comp_assoc (associatorInvHom P I Q),
        ← Hom.comp_assoc (r.tensor q) (associatorInvHom P I Q), Hom.tensor_comp,
        Hom.id_comp, ← leftUnitHom_tensor]

private theorem bimod_comp_mapH {A B R : Bimodule C E} (g : Bimodule.Hom B R)
    (f : Bimodule.Hom A B) (c : C.Obj) (e : E.Obj) (ξ : (A.obj c e).H) :
    ((g.comp f).app c e).mapH ξ = (g.app c e).mapH ((f.app c e).mapH ξ) :=
  (g.app c e).mapH_comp (f.app c e) ξ

private theorem mapH_triangle_cancel {X Y Z : Bimodule C E}
    (a b : Bimodule.Hom X Y) (u v w : Bimodule.Hom Z X) (c : C.Obj) (e : E.Obj)
    (hb : (b.app c e).QuasiIso) (hu : (u.app c e).QuasiIso)
    (h1 : b.comp v = b.comp w) (h2 : a.comp u = a.comp w) (h3 : a.comp v = b.comp u)
    (ξ : (X.obj c e).H) :
    (a.app c e).mapH ξ = (b.app c e).mapH ξ := by
  have hvw : ∀ η, (v.app c e).mapH η = (w.app c e).mapH η := fun η => by
    apply hb.1
    exact (bimod_comp_mapH b v c e η).symm.trans
      ((congrArg (fun f : Bimodule.Hom Z Y => (f.app c e).mapH η) h1).trans
        (bimod_comp_mapH b w c e η))
  obtain ⟨η, rfl⟩ := hu.2 ξ
  exact (bimod_comp_mapH a u c e η).symm.trans
    ((congrArg (fun f : Bimodule.Hom Z Y => (f.app c e).mapH η) h2).trans
      ((bimod_comp_mapH a w c e η).trans
        ((congrArg (a.app c e).mapH (hvw η).symm).trans
          ((bimod_comp_mapH a v c e η).symm.trans
            ((congrArg (fun f : Bimodule.Hom Z Y => (f.app c e).mapH η) h3).trans
              (bimod_comp_mapH b u c e η))))))

/-- Objectwise cohomology-level inverse-associator Mac Lane unit triangle (proved directly from
strict bimodule identities and bar-tested unit quasi-isomorphisms, without localization). -/
theorem associatorInvHom_triangle_mapH (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (e : E.Obj) (ξ : (tensorObj P ((diagonal D).tensor Q) c e).H) :
    ((((rightUnitHom P).tensor (Hom.id Q)).comp
        (associatorInvHom P (diagonal D) Q)).app c e).mapH ξ =
      (((Hom.id P).tensor (leftUnitHom Q)).app c e).mapH ξ :=
  mapH_triangle_cancel
    (((rightUnitHom P).tensor (Hom.id Q)).comp (associatorInvHom P (diagonal D) Q))
    ((Hom.id P).tensor (leftUnitHom Q))
    (((rightUnitHom P).tensor (Hom.id ((diagonal D).tensor Q))).comp
      (associatorInvHom P (diagonal D) ((diagonal D).tensor Q)))
    ((Hom.id P).tensor ((Hom.id (diagonal D)).tensor (leftUnitHom Q)))
    ((Hom.id P).tensor (leftUnitHom ((diagonal D).tensor Q)))
    c e (id_tensor_leftUnitHom_quasiIso P Q c e)
    (quasiIso_comp (barAssocInv_quasiIso P (diagonal D) ((diagonal D).tensor Q) c e)
      (rightUnitHom_tensor_id_quasiIso P ((diagonal D).tensor Q) c e))
    (unitLater_twice_local P Q) (unitEarlier_twice_local P Q) (unitInterchange_local P Q) ξ

/-- Objectwise cohomology-level forward-associator Mac Lane unit triangle. -/
theorem associatorHom_triangle_mapH (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (e : E.Obj) (ξ : (tensorObj (P.tensor (diagonal D)) Q c e).H) :
    ((((Hom.id P).tensor (leftUnitHom Q)).comp
        (associatorHom P (diagonal D) Q)).app c e).mapH ξ =
      (((rightUnitHom P).tensor (Hom.id Q)).app c e).mapH ξ := by
  let α := associatorHom P (diagonal D) Q
  let αi := associatorInvHom P (diagonal D) Q
  let r := (rightUnitHom P).tensor (Hom.id Q)
  let l := (Hom.id P).tensor (leftUnitHom Q)
  have htri := associatorInvHom_triangle_mapH P Q c e ((α.app c e).mapH ξ)
  have h1 : (r.app c e).mapH ((αi.app c e).mapH ((α.app c e).mapH ξ)) = (r.app c e).mapH ξ := by
    have hinv : (αi.comp α).app c e = GComplex.Hom.id _ :=
      congrArg (fun f : Bimodule.Hom _ _ => f.app c e) (associatorInvHom_inv P (diagonal D) Q)
    have hcomp := ((αi.app c e).mapH_comp (α.app c e) ξ).symm
    have heval : ((αi.comp α).app c e).mapH ξ = ξ := by
      rw [hinv, GComplex.Hom.mapH_id]
    exact congrArg (r.app c e).mapH (hcomp.trans heval)
  have h2 : ((r.comp αi).app c e).mapH ((α.app c e).mapH ξ) = (r.app c e).mapH ξ :=
    ((r.app c e).mapH_comp (αi.app c e) ((α.app c e).mapH ξ)).trans h1
  exact ((l.app c e).mapH_comp (α.app c e) ξ).trans (htri.symm.trans h2)

/-- Exterior left-unit and right-unit coherence equations on cohomology. -/
theorem exterior_unit_associator_mapH (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (e : E.Obj) :
    (∀ ξ, ((leftUnitHom (P.tensor Q)).app c e).mapH ξ =
      (((leftUnitHom P).tensor (Hom.id Q)).app c e).mapH
        (((associatorInvHom (diagonal C) P Q).app c e).mapH ξ)) ∧
    (∀ η, ((rightUnitHom (P.tensor Q)).app c e).mapH
        (((associatorInvHom P Q (diagonal E)).app c e).mapH η) =
      (((Hom.id P).tensor (rightUnitHom Q)).app c e).mapH η) := by
  constructor
  · intro ξ
    have h1 := congrArg (fun f : Bimodule.Hom _ _ => (f.app c e).mapH ξ)
      (leftUnitHom_tensor P Q)
    exact h1.trans ((((leftUnitHom P).tensor (Hom.id Q)).app c e).mapH_comp
      ((associatorInvHom (diagonal C) P Q).app c e) ξ)
  · intro η
    have h1 := ((rightUnitHom (P.tensor Q)).app c e).mapH_comp
      ((associatorInvHom P Q (diagonal E)).app c e) η
    have h2 := congrArg (fun f : Bimodule.Hom _ _ => (f.app c e).mapH η)
      (rightUnitHom_tensor P Q)
    exact h1.symm.trans h2

section LocalizedCategory

attribute [local instance] strictCategory

/-- In the localized bimodule category, the left unit is an isomorphism. -/
theorem leftUnitHom_isIso_localized (P : Bimodule C D) :
    IsIso ((objectwiseQuasiIso C D).Q.map (leftUnitHom P)) :=
  (objectwiseQuasiIso C D).Q_inverts (leftUnitHom P) (leftUnitHom_quasiIso P)

/-- In the localized bimodule category, the right unit is an isomorphism. -/
theorem rightUnitHom_isIso_localized (P : Bimodule C D) :
    IsIso ((objectwiseQuasiIso C D).Q.map (rightUnitHom P)) :=
  (objectwiseQuasiIso C D).Q_inverts (rightUnitHom P) (rightUnitHom_quasiIso P)

/-- In the localized bimodule category, `id ⊗ leftUnit` is an isomorphism. -/
theorem id_tensor_leftUnitHom_isIso_localized (P : Bimodule C D) (Q : Bimodule D E) :
    IsIso ((objectwiseQuasiIso C E).Q.map ((Hom.id P).tensor (leftUnitHom Q))) :=
  (objectwiseQuasiIso C E).Q_inverts _ (id_tensor_leftUnitHom_quasiIso P Q)

/-- In the localized bimodule category, `rightUnit ⊗ id` is an isomorphism. -/
theorem rightUnitHom_tensor_id_isIso_localized (P : Bimodule C D) (Q : Bimodule D E) :
    IsIso ((objectwiseQuasiIso C E).Q.map ((rightUnitHom P).tensor (Hom.id Q))) :=
  (objectwiseQuasiIso C E).Q_inverts _ (rightUnitHom_tensor_id_quasiIso P Q)

/-- In the localized bimodule category, the inverse bar associator is an isomorphism. -/
theorem associatorInvHom_isIso_localized (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F) :
    IsIso ((objectwiseQuasiIso C F).Q.map (associatorInvHom P Q R)) :=
  (objectwiseQuasiIso C F).Q_inverts _ (barAssocInv_quasiIso P Q R)

/-- In the localized bimodule category, left and right unit naturality squares commute. -/
theorem unitHom_natural_localized {P P' : Bimodule C D} (φ : Bimodule.Hom P P') :
    let Q := (objectwiseQuasiIso C D).Q
    Q.map ((Hom.id (diagonal C)).tensor φ) ≫ Q.map (leftUnitHom P') =
      Q.map (leftUnitHom P) ≫ Q.map φ ∧
    Q.map (φ.tensor (Hom.id (diagonal D))) ≫ Q.map (rightUnitHom P') =
      Q.map (rightUnitHom P) ≫ Q.map φ := by
  intro Q
  constructor
  · rw [← Q.map_comp, ← Q.map_comp]
    exact congrArg (fun f => Q.map f) (leftUnitHom_natural φ)
  · rw [← Q.map_comp, ← Q.map_comp]
    exact congrArg (fun f => Q.map f) (rightUnitHom_natural φ)

/-- In the localized bimodule category, the diagonal left and right unit maps coincide. -/
theorem diagonal_units_eq_localized (C : DGCat k) :
    (objectwiseQuasiIso C C).Q.map (leftUnitHom (diagonal C)) =
      (objectwiseQuasiIso C C).Q.map (rightUnitHom (diagonal C)) := by
  rw [diagonal_leftUnitHom_eq_rightUnitHom C]

/-- Bundled Section-2 package unifying left/right bar units, explicit sections and retractions,
bar-tested unit quasi-isomorphisms, cohomology-level unit triangles, and localized unit
coherence. -/
structure StrictBarUnitCoherencePackage (C D E : DGCat k) where
  /-- Left composable bimodule. -/
  P : Bimodule C D
  /-- Right composable bimodule. -/
  Q : Bimodule D E
  /-- Objectwise cohomology equivalence for the left unit on `P`. -/
  leftUnitP : ∀ c d, (tensorObj (diagonal C) P c d).H ≃ₗ[k] (P.obj c d).H
  /-- Objectwise cohomology equivalence for the right unit on `P`. -/
  rightUnitP : ∀ c d, (tensorObj P (diagonal D) c d).H ≃ₗ[k] (P.obj c d).H
  /-- Objectwise cohomology equivalence for the left unit on `Q`. -/
  leftUnitQ : ∀ d e, (tensorObj (diagonal D) Q d e).H ≃ₗ[k] (Q.obj d e).H
  /-- Objectwise cohomology equivalence for the right unit on `Q`. -/
  rightUnitQ : ∀ d e, (tensorObj Q (diagonal E) d e).H ≃ₗ[k] (Q.obj d e).H
  /-- Bar-tested middle left-unit cohomology equivalence. -/
  midLeftUnit : ∀ c e, (tensorObj P ((diagonal D).tensor Q) c e).H ≃ₗ[k] (tensorObj P Q c e).H
  /-- Bar-tested middle right-unit cohomology equivalence. -/
  midRightUnit : ∀ c e, (tensorObj (P.tensor (diagonal D)) Q c e).H ≃ₗ[k] (tensorObj P Q c e).H
  /-- Cohomology-level Mac Lane unit triangle (inverse associator form). -/
  triangleInv_mapH : ∀ c e ξ,
    ((((rightUnitHom P).tensor (Hom.id Q)).comp
        (associatorInvHom P (diagonal D) Q)).app c e).mapH ξ =
      (((Hom.id P).tensor (leftUnitHom Q)).app c e).mapH ξ
  /-- Cohomology-level Mac Lane unit triangle (forward associator form). -/
  triangle_mapH : ∀ c e ξ,
    ((((Hom.id P).tensor (leftUnitHom Q)).comp
        (associatorHom P (diagonal D) Q)).app c e).mapH ξ =
      (((rightUnitHom P).tensor (Hom.id Q)).app c e).mapH ξ
  /-- Localized Mac Lane unit triangle (inverse associator form). -/
  triangleInv_localized :
    (objectwiseQuasiIso C E).Q.map
      (((rightUnitHom P).tensor (Hom.id Q)).comp (associatorInvHom P (diagonal D) Q)) =
    (objectwiseQuasiIso C E).Q.map ((Hom.id P).tensor (leftUnitHom Q))
  /-- Localized Mac Lane unit triangle (forward associator form). -/
  triangle_localized :
    (objectwiseQuasiIso C E).Q.map
      (((Hom.id P).tensor (leftUnitHom Q)).comp (associatorHom P (diagonal D) Q)) =
    (objectwiseQuasiIso C E).Q.map ((rightUnitHom P).tensor (Hom.id Q))

/-- Canonical construction of `StrictBarUnitCoherencePackage` for any composable pair `(P, Q)`. -/
def StrictBarUnitCoherencePackage.mkOfPair (P : Bimodule C D) (Q : Bimodule D E) :
    StrictBarUnitCoherencePackage C D E where
  P := P
  Q := Q
  leftUnitP := leftUnitHEquiv P
  rightUnitP := rightUnitHEquiv P
  leftUnitQ := leftUnitHEquiv Q
  rightUnitQ := rightUnitHEquiv Q
  midLeftUnit := idTensorLeftUnitHEquiv P Q
  midRightUnit := rightUnitTensorIdHEquiv P Q
  triangleInv_mapH := associatorInvHom_triangle_mapH P Q
  triangle_mapH := associatorHom_triangle_mapH P Q
  triangleInv_localized := associatorInvHom_triangle P Q
  triangle_localized := associatorHom_triangle P Q

end LocalizedCategory

end BarUnitEquivalencesAndTriangles

/-! ## 3. Cyclic Hochschild Trace Modules, Internal Differentials & Gradings -/

section ReducedLettersAndNormalizedTrace

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Off the diagonal, the scalar-identity subcomplex is trivial. -/
theorem identitiesSubcomplex_carrier_eq_bot_of_ne (C : DGCat k) {a b : C.Obj} (h : a ≠ b) :
    (identitiesSubcomplex C a b).carrier = ⊥ :=
  identities_eq_bot C h

/-- On the diagonal, the bigraded reduction chain map kills the object identity. -/
@[simp] theorem reduceHom_id (C : DGCat k) (a : C.Obj) :
    (reduceHom C a a).f (C.id a) = 0 :=
  reduce_id C a

/-- Off the diagonal, the reduction chain map `reduceHom C a b` is a linear bijection. -/
theorem reduceHom_bijective_of_ne (C : DGCat k) {a b : C.Obj} (h : a ≠ b) :
    Function.Bijective (reduceHom C a b).f := by
  refine ⟨?_, (identities C a b).mkQ_surjective⟩
  rw [← LinearMap.ker_eq_bot]
  change LinearMap.ker (identities C a b).mkQ = ⊥
  rw [Submodule.ker_mkQ, identities_eq_bot C h]

/-- Off the diagonal, the reduction chain map is a quasi-isomorphism. -/
theorem reduceHom_quasiIso_of_ne (C : DGCat k) {a b : C.Obj} (h : a ≠ b) :
    (reduceHom C a b).QuasiIso :=
  (reduceHom C a b).quasiIso_of_bijective (reduceHom_bijective_of_ne C h)

/-- The differential of `reducedComplex C a b` coincides strictly with `reducedD C a b`. -/
theorem reducedComplex_d_eq_reducedD (C : DGCat k) (a b : C.Obj) :
    (reducedComplex C a b).d = reducedD C a b :=
  LinearMap.ext fun x => by
    rcases (identities C a b).mkQ_surjective x with ⟨f, rfl⟩
    exact ((reduceHom C a b).comm_apply f).symm

/-- The parity operator of `reducedComplex C a b` coincides strictly with `reducedParity C a b`. -/
theorem reducedComplex_sgn_eq_reducedParity (C : DGCat k) (a b : C.Obj) :
    (reducedComplex C a b).sgn = reducedParity C a b :=
  LinearMap.ext fun x => by
    rcases (identities C a b).mkQ_surjective x with ⟨f, rfl⟩
    exact ((reduceHom C a b).sgn_apply f).symm

/-- Normalized coefficient maps commute with the internal tail differential `tailD`. -/
theorem tailMap_comm_tailD {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj),
      tailMap φ a n c ∘ₗ tailD P a n c = tailD Q a n c ∘ₗ tailMap φ a n c
  | 0, c => (φ.app a c).comm
  | n + 1, c => by
    change (DirectSum.lmap fun b =>
          TensorProduct.map (LinearMap.id : Reduced C b c →ₗ[k] Reduced C b c)
            (tailMap φ a n b)) ∘ₗ
        (DirectSum.lmap fun b =>
          tensorInternal (-reducedD C b c) (-reducedParity C b c) (tailD P a n b)) =
      (DirectSum.lmap fun b =>
          tensorInternal (-reducedD C b c) (-reducedParity C b c) (tailD Q a n b)) ∘ₗ
        (DirectSum.lmap fun b =>
          TensorProduct.map (LinearMap.id : Reduced C b c →ₗ[k] Reduced C b c)
            (tailMap φ a n b))
    rw [← DirectSum.lmap_comp, ← DirectSum.lmap_comp]
    congr 1
    funext b
    refine TensorProduct.ext' fun f x => ?_
    have ih := LinearMap.congr_fun (tailMap_comm_tailD φ a n b) x
    simp only [tensorInternal, LinearMap.comp_apply, LinearMap.add_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, map_add]
    exact congrArg (fun z => (-reducedD C b c) f ⊗ₜ[k] tailMap φ a n b x +
      (-reducedParity C b c) f ⊗ₜ[k] z) ih

/-- Recursive bigraded chain map on `tailComplex` induced by a strict bimodule morphism. -/
def tailComplexMapHom {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (a : C.Obj) :
    (n : ℕ) → (c : C.Obj) → GComplex.Hom (tailComplex P a n c) (tailComplex Q a n c)
  | 0, c => φ.app a c
  | n + 1, c => GComplex.sumLiftHom fun b =>
      (GComplex.sumInclHom (fun b => ((reducedComplex C b c).shift).tensor
        (tailComplex Q a n b)) b).comp
        ((GComplex.Hom.id ((reducedComplex C b c).shift)).tensorMap
          (tailComplexMapHom φ a n b))

/-- `tailEquiv` intertwines `tailComplexMapHom` with `Trace.tailMap`. -/
theorem tailEquiv_tailComplexMapHom {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj),
      (tailEquiv Q a n c).toLinearMap ∘ₗ (tailComplexMapHom φ a n c).f =
        tailMap φ a n c ∘ₗ (tailEquiv P a n c).toLinearMap
  | 0, _ => rfl
  | n + 1, c => by
    classical
    refine GComplex.sum_ext fun b z => ?_
    let lhsL : ((reducedComplex C b c).shift.tensor (tailComplex P a n b)).V →ₗ[k]
        Tail Q a (n + 1) c :=
      (tailEquiv Q a (n + 1) c).toLinearMap ∘ₗ (tailComplexMapHom φ a (n + 1) c).f ∘ₗ
        GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor
          (tailComplex P a n b)) b
    let rhsL : ((reducedComplex C b c).shift.tensor (tailComplex P a n b)).V →ₗ[k]
        Tail Q a (n + 1) c :=
      tailMap φ a (n + 1) c ∘ₗ (tailEquiv P a (n + 1) c).toLinearMap ∘ₗ
        GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor
          (tailComplex P a n b)) b
    suffices hmap : lhsL = rhsL from LinearMap.congr_fun hmap z
    refine TensorProduct.ext' fun f x => ?_
    have ih := LinearMap.congr_fun (tailEquiv_tailComplexMapHom φ a n b) x
    have hlift : (tailComplexMapHom φ a (n + 1) c).f
        (GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor
          (tailComplex P a n b)) b (f ⊗ₜ[k] x)) =
      GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor
        (tailComplex Q a n b)) b (f ⊗ₜ[k] (tailComplexMapHom φ a n b).f x) :=
      GComplex.sumLiftHom_incl
        (fun b => (GComplex.sumInclHom (fun b => ((reducedComplex C b c).shift).tensor
          (tailComplex Q a n b)) b).comp
          ((GComplex.Hom.id ((reducedComplex C b c).shift)).tensorMap
            (tailComplexMapHom φ a n b))) b (f ⊗ₜ[k] x)
    change (tailEquiv Q a (n + 1) c) ((tailComplexMapHom φ a (n + 1) c).f
        (GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor
          (tailComplex P a n b)) b (f ⊗ₜ[k] x))) =
      tailMap φ a (n + 1) c ((tailEquiv P a (n + 1) c)
        (GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor
          (tailComplex P a n b)) b (f ⊗ₜ[k] x)))
    rw [hlift, tailEquiv_gen, tailEquiv_gen]
    change GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor
        (normalizedTail Q a n b)) b (f ⊗ₜ[k] tailEquiv Q a n b ((tailComplexMapHom φ a n b).f x)) =
      DirectSum.lmap (fun b => TensorProduct.map (LinearMap.id : Reduced C b c →ₗ[k] Reduced C b c)
        (tailMap φ a n b))
        (DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail P a n b) b
          (f ⊗ₜ[k] tailEquiv P a n b x))
    rw [DirectSum.lmap_lof, TensorProduct.map_tmul, LinearMap.id_apply]
    exact congrArg (fun w => DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail Q a n b) b
      (f ⊗ₜ[k] w)) ih

/-- `Trace.tailMap` preserves the total bigrading on every normalized tail. -/
theorem tailMap_mem {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (a : C.Obj) (n : ℕ) (c : C.Obj)
    {h q : ℤ} {x : Tail P a n c} (hx : x ∈ (normalizedTail P a n c).deg h q) :
    tailMap φ a n c x ∈ (normalizedTail Q a n c).deg h q := by
  refine ⟨(tailComplexMapHom φ a n c).f ((tailEquiv P a n c).symm x),
    (tailComplexMapHom φ a n c).deg_le h q (normalizedTail_symm_mem P a n c hx), ?_⟩
  have h1 := LinearMap.congr_fun (tailEquiv_tailComplexMapHom φ a n c) ((tailEquiv P a n c).symm x)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] using h1

/-- Normalized tail functoriality upgraded to a bigraded chain map on `normalizedTail`. -/
def normalizedTailMapHom {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (a : C.Obj)
    (n : ℕ) (c : C.Obj) :
    GComplex.Hom (normalizedTail P a n c) (normalizedTail Q a n c) where
  f := tailMap φ a n c
  comm := by
    rw [normalizedTail_d, normalizedTail_d]
    exact tailMap_comm_tailD φ a n c
  deg_le _ _ _ hx := tailMap_mem φ a n c hx

/-- Normalized cyclic-layer functoriality upgraded to a bigraded chain map on `layerComplex`. -/
def layerMapHom {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (n : ℕ) :
    GComplex.Hom (layerComplex P n) (layerComplex Q n) where
  f := layerMap φ n
  comm := by
    classical
    dsimp only [layerComplex]
    refine GComplex.sum_ext fun a x => ?_
    change layerMap φ n ((GComplex.sum C.Obj fun a => normalizedTail P a n a).d
        (GComplex.sumIncl (fun a => normalizedTail P a n a) a x)) =
      (GComplex.sum C.Obj fun a => normalizedTail Q a n a).d
        (layerMap φ n (GComplex.sumIncl (fun a => normalizedTail P a n a) a x))
    rw [GComplex.sum_d_incl]
    change DirectSum.lmap (fun a => tailMap φ a n a)
        (DirectSum.lof k C.Obj (fun a => Tail P a n a) a ((normalizedTail P a n a).d x)) =
      (GComplex.sum C.Obj fun a => normalizedTail Q a n a).d
        (DirectSum.lmap (fun a => tailMap φ a n a)
          (DirectSum.lof k C.Obj (fun a => Tail P a n a) a x))
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof]
    change GComplex.sumIncl (fun a => normalizedTail Q a n a) a
        ((normalizedTailMapHom φ a n a).f ((normalizedTail P a n a).d x)) =
      (GComplex.sum C.Obj fun a => normalizedTail Q a n a).d
        (GComplex.sumIncl (fun a => normalizedTail Q a n a) a
          ((normalizedTailMapHom φ a n a).f x))
    rw [GComplex.sum_d_incl, (normalizedTailMapHom φ a n a).comm_apply]
  deg_le h q x hx := by
    classical
    dsimp only [layerComplex] at hx ⊢
    refine GComplex.sum_deg_le (A := fun a => normalizedTail P a n a)
      (S := ((GComplex.sum C.Obj fun a => normalizedTail Q a n a).deg h q).comap (layerMap φ n))
      (fun a y hy => ?_) hx
    change DirectSum.lmap (fun a => tailMap φ a n a)
        (DirectSum.lof k C.Obj (fun a => Tail P a n a) a y) ∈
      (GComplex.sum C.Obj fun a => normalizedTail Q a n a).deg h q
    rw [DirectSum.lmap_lof]
    exact GComplex.sumIncl_mem (fun a => normalizedTail Q a n a) a (tailMap_mem φ a n a hy)

private theorem nat_sumIncl_eq_lof (A : ℕ → GComplex k) (n : ℕ) (x : (A n).V) :
    GComplex.sumIncl A n x = DirectSum.lof k ℕ (fun m => (A m).V) n x := by
  change (letI := Classical.decEq ℕ; DirectSum.lof k ℕ (fun m => (A m).V) n x) =
    (letI := instDecidableEqNat; DirectSum.lof k ℕ (fun m => (A m).V) n x)
  exact lof_dec_irrel (N := fun m => (A m).V) (Classical.decEq ℕ) instDecidableEqNat n x

private theorem layer_lof_eq_sumIncl (P : Bimodule C C) (n : ℕ) (x : Layer P n) :
    DirectSum.lof k ℕ (Layer P) n x = GComplex.sumIncl (layerComplex P) n x :=
  (nat_sumIncl_eq_lof (layerComplex P) n x).symm

/-- Full normalized trace functoriality upgraded to a bigraded chain map on `internalComplex`. -/
def internalMapHom {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) :
    GComplex.Hom (internalComplex P) (internalComplex Q) where
  f := Trace.map φ
  comm := by
    dsimp only [internalComplex]
    refine GComplex.sum_ext fun n x => ?_
    change Trace.map φ ((GComplex.sum ℕ (layerComplex P)).d
        (GComplex.sumIncl (layerComplex P) n x)) =
      (GComplex.sum ℕ (layerComplex Q)).d (Trace.map φ (GComplex.sumIncl (layerComplex P) n x))
    rw [GComplex.sum_d_incl, nat_sumIncl_eq_lof, nat_sumIncl_eq_lof]
    change DirectSum.lmap (fun n => layerMap φ n)
        (DirectSum.lof k ℕ (Layer P) n ((layerComplex P n).d x)) =
      (GComplex.sum ℕ (layerComplex Q)).d (DirectSum.lmap (fun n => layerMap φ n)
        (DirectSum.lof k ℕ (Layer P) n x))
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof, layer_lof_eq_sumIncl Q, layer_lof_eq_sumIncl Q,
      GComplex.sum_d_incl]
    exact congrArg (GComplex.sumIncl (layerComplex Q) n) ((layerMapHom φ n).comm_apply x)
  deg_le h q x hx := by
    dsimp only [internalComplex] at hx ⊢
    refine GComplex.sum_deg_le (A := layerComplex P)
      (S := ((GComplex.sum ℕ (layerComplex Q)).deg h q).comap (Trace.map φ))
      (fun n y hy => ?_) hx
    change Trace.map φ (GComplex.sumIncl (layerComplex P) n y) ∈
      (GComplex.sum ℕ (layerComplex Q)).deg h q
    rw [nat_sumIncl_eq_lof]
    change DirectSum.lmap (fun n => layerMap φ n) (DirectSum.lof k ℕ (Layer P) n y) ∈
      (GComplex.sum ℕ (layerComplex Q)).deg h q
    rw [DirectSum.lmap_lof, layer_lof_eq_sumIncl Q]
    exact GComplex.sumIncl_mem (layerComplex Q) n ((layerMapHom φ n).deg_le h q hy)

/-- `internalMapHom` preserves the identity bimodule morphism strictly. -/
theorem internalMapHom_id (P : Bimodule C C) :
    internalMapHom (Bimodule.Hom.id P) = GComplex.Hom.id (internalComplex P) :=
  GComplex.Hom.ext (Trace.map_id P)

/-- `internalMapHom` preserves composition of strict bimodule morphisms. -/
theorem internalMapHom_comp {P Q R : Bimodule C C} (ψ : Bimodule.Hom Q R) (φ : Bimodule.Hom P Q) :
    internalMapHom (ψ.comp φ) = (internalMapHom ψ).comp (internalMapHom φ) :=
  GComplex.Hom.ext (Trace.map_comp ψ φ)

/-- The normalized internal differential `internalD` is natural in strict bimodule morphisms. -/
theorem internalD_natural {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (x : Chains P) :
    Trace.map φ (internalD P x) = internalD Q (Trace.map φ x) := by
  rw [← internalComplex_d P, ← internalComplex_d Q]
  exact (internalMapHom φ).comm_apply x

/-- Length-zero coefficient inclusion upgraded to a bigraded chain map into `internalComplex P`. -/
def internalInsertZeroHom (P : Bimodule C C) (a : C.Obj) :
    GComplex.Hom (P.obj a a) (internalComplex P) where
  f := insertZero P a
  comm := LinearMap.ext fun x => by
    classical
    dsimp only [internalComplex]
    change DirectSum.lof k ℕ (Layer P) 0
        (DirectSum.lof k C.Obj (fun b => Tail P b 0 b) a ((P.obj a a).d x)) =
      (GComplex.sum ℕ (layerComplex P)).d
        (DirectSum.lof k ℕ (Layer P) 0 (DirectSum.lof k C.Obj (fun b => Tail P b 0 b) a x))
    rw [layer_lof_eq_sumIncl P, layer_lof_eq_sumIncl P, GComplex.sum_d_incl]
    refine congrArg (GComplex.sumIncl (layerComplex P) 0) ?_
    dsimp only [layerComplex]
    change GComplex.sumIncl (fun b => normalizedTail P b 0 b) a ((P.obj a a).d x) =
      (GComplex.sum C.Obj fun b => normalizedTail P b 0 b).d
        (GComplex.sumIncl (fun b => normalizedTail P b 0 b) a x)
    rw [GComplex.sum_d_incl, normalizedTail_d P a 0 a]
    rfl
  deg_le h q x hx := by
    classical
    dsimp only [internalComplex]
    change DirectSum.lof k ℕ (Layer P) 0 (DirectSum.lof k C.Obj (fun b => Tail P b 0 b) a x) ∈
      (GComplex.sum ℕ (layerComplex P)).deg h q
    rw [layer_lof_eq_sumIncl P]
    refine GComplex.sumIncl_mem (layerComplex P) 0 ?_
    dsimp only [layerComplex]
    refine GComplex.sumIncl_mem (fun b => normalizedTail P b 0 b) a ?_
    rw [normalizedTail_degree_zero]
    exact hx

/-- Length-zero coefficient projection upgraded to a bigraded chain map out of
`internalComplex P`. -/
def internalProjectZeroHom (P : Bimodule C C) (a : C.Obj) :
    GComplex.Hom (internalComplex P) (P.obj a a) where
  f := projectZero P a
  comm := by
    classical
    dsimp only [internalComplex]
    refine GComplex.sum_ext fun n y => ?_
    change projectZero P a ((GComplex.sum ℕ (layerComplex P)).d
        (GComplex.sumIncl (layerComplex P) n y)) =
      (P.obj a a).d (projectZero P a (GComplex.sumIncl (layerComplex P) n y))
    rw [GComplex.sum_d_incl, nat_sumIncl_eq_lof, nat_sumIncl_eq_lof]
    cases n with
    | zero =>
      dsimp only [layerComplex]
      refine LinearMap.congr_fun
        (GComplex.sum_ext (A := fun b => normalizedTail P b 0 b)
          (f := projectZero P a ∘ₗ DirectSum.lof k ℕ (Layer P) 0 ∘ₗ
            (GComplex.sum C.Obj fun b => normalizedTail P b 0 b).d)
          (g := (P.obj a a).d ∘ₗ projectZero P a ∘ₗ DirectSum.lof k ℕ (Layer P) 0)
          fun b x => ?_) y
      change DirectSum.component k C.Obj (fun c => Tail P c 0 c) a
          (DirectSum.component k ℕ (Layer P) 0 (DirectSum.lof k ℕ (Layer P) 0
            ((GComplex.sum C.Obj fun c => normalizedTail P c 0 c).d
              (GComplex.sumIncl (fun c => normalizedTail P c 0 c) b x)))) =
        (P.obj a a).d (DirectSum.component k C.Obj (fun c => Tail P c 0 c) a
          (DirectSum.component k ℕ (Layer P) 0 (DirectSum.lof k ℕ (Layer P) 0
            (GComplex.sumIncl (fun c => normalizedTail P c 0 c) b x))))
      rw [GComplex.sum_d_incl, DirectSum.component.lof_self, DirectSum.component.lof_self]
      change DirectSum.component k C.Obj (fun c => Tail P c 0 c) a
          (DirectSum.lof k C.Obj (fun c => Tail P c 0 c) b ((normalizedTail P b 0 b).d x)) =
        (P.obj a a).d (DirectSum.component k C.Obj (fun c => Tail P c 0 c) a
          (DirectSum.lof k C.Obj (fun c => Tail P c 0 c) b x))
      by_cases hba : b = a
      · subst hba
        rw [DirectSum.component.lof_self, DirectSum.component.lof_self, normalizedTail_d P b 0 b]
        rfl
      · rw [DirectSum.component.of, DirectSum.component.of, dite_eq_right hba, dite_eq_right hba,
          map_zero]
    | succ n =>
      change DirectSum.component k C.Obj (fun c => Tail P c 0 c) a
          (DirectSum.component k ℕ (Layer P) 0
            (DirectSum.lof k ℕ (Layer P) (n + 1) ((layerComplex P (n + 1)).d y))) =
        (P.obj a a).d (DirectSum.component k C.Obj (fun c => Tail P c 0 c) a
          (DirectSum.component k ℕ (Layer P) 0 (DirectSum.lof k ℕ (Layer P) (n + 1) y)))
      rw [DirectSum.component.of, DirectSum.component.of,
        dite_eq_right (Nat.succ_ne_zero n), dite_eq_right (Nat.succ_ne_zero n), map_zero, map_zero]
  deg_le h q x hx := by
    classical
    dsimp only [internalComplex] at hx
    refine GComplex.sum_deg_le (A := layerComplex P)
      (S := ((P.obj a a).deg h q).comap (projectZero P a)) (fun n y hy => ?_) hx
    cases n with
    | zero =>
      dsimp only [layerComplex] at hy
      refine GComplex.sum_deg_le (A := fun b => normalizedTail P b 0 b)
        (S := (((P.obj a a).deg h q).comap (projectZero P a)).comap
          (GComplex.sumIncl (layerComplex P) 0)) (fun b z hz => ?_) hy
      change projectZero P a (GComplex.sumIncl (layerComplex P) 0
          (GComplex.sumIncl (fun c => normalizedTail P c 0 c) b z)) ∈ (P.obj a a).deg h q
      rw [nat_sumIncl_eq_lof]
      change DirectSum.component k C.Obj (fun c => Tail P c 0 c) a
          (DirectSum.component k ℕ (Layer P) 0 (DirectSum.lof k ℕ (Layer P) 0
            (DirectSum.lof k C.Obj (fun c => Tail P c 0 c) b z))) ∈ (P.obj a a).deg h q
      rw [DirectSum.component.lof_self]
      by_cases hba : b = a
      · subst hba
        rw [DirectSum.component.lof_self]
        rwa [normalizedTail_degree_zero] at hz
      · rw [DirectSum.component.of, dite_eq_right hba]
        exact zero_mem _
    | succ n =>
      change projectZero P a (GComplex.sumIncl (layerComplex P) (n + 1) y) ∈ (P.obj a a).deg h q
      rw [nat_sumIncl_eq_lof]
      change DirectSum.component k C.Obj (fun c => Tail P c 0 c) a
          (DirectSum.component k ℕ (Layer P) 0
            (DirectSum.lof k ℕ (Layer P) (n + 1) y)) ∈ (P.obj a a).deg h q
      rw [DirectSum.component.of, dite_eq_right (Nat.succ_ne_zero n), map_zero]
      exact zero_mem _

/-- `internalProjectZeroHom` strictly retracts `internalInsertZeroHom` as chain maps. -/
theorem projectZeroHom_comp_insertZeroHom (P : Bimodule C C) (a : C.Obj) :
    (internalProjectZeroHom P a).comp (internalInsertZeroHom P a) = GComplex.Hom.id (P.obj a a) :=
  GComplex.Hom.ext (LinearMap.ext (projectZero_insertZero P a))

/-- `internalInsertZeroHom` is strictly natural with respect to `internalMapHom`. -/
theorem internalMapHom_insertZero {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (a : C.Obj) :
    (internalMapHom φ).comp (internalInsertZeroHom P a) =
      (internalInsertZeroHom Q a).comp (φ.app a a) :=
  GComplex.Hom.ext (LinearMap.ext fun x => by
    classical
    change DirectSum.lmap (fun n => layerMap φ n)
        (DirectSum.lof k ℕ (Layer P) 0
          (DirectSum.lof k C.Obj (fun b => Tail P b 0 b) a x)) =
      DirectSum.lof k ℕ (Layer Q) 0
        (DirectSum.lof k C.Obj (fun b => Tail Q b 0 b) a ((φ.app a a).f x))
    rw [DirectSum.lmap_lof]
    exact congrArg (DirectSum.lof k ℕ (Layer Q) 0)
      (DirectSum.lmap_lof (fun b => tailMap φ b 0 b) a x))

/-- `internalProjectZeroHom` is strictly natural with respect to `internalMapHom`. -/
theorem projectZeroHom_internalMapHom {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (a : C.Obj) :
    (internalProjectZeroHom Q a).comp (internalMapHom φ) =
      (φ.app a a).comp (internalProjectZeroHom P a) :=
  GComplex.Hom.ext (GComplex.sum_ext fun n y => by
    classical
    cases n with
    | zero =>
      refine LinearMap.congr_fun (GComplex.sum_ext (A := fun b => normalizedTail P b 0 b)
        (f := projectZero Q a ∘ₗ Trace.map φ ∘ₗ GComplex.sumIncl (layerComplex P) 0)
        (g := (φ.app a a).f ∘ₗ projectZero P a ∘ₗ GComplex.sumIncl (layerComplex P) 0)
        fun b x => ?_) y
      change projectZero Q a (Trace.map φ (GComplex.sumIncl (layerComplex P) 0
          (DirectSum.lof k C.Obj (fun c => Tail P c 0 c) b x))) =
        (φ.app a a).f (projectZero P a (GComplex.sumIncl (layerComplex P) 0
          (DirectSum.lof k C.Obj (fun c => Tail P c 0 c) b x)))
      rw [nat_sumIncl_eq_lof]
      change DirectSum.component k C.Obj (fun c => Tail Q c 0 c) a
          (DirectSum.component k ℕ (Layer Q) 0
            (DirectSum.lmap (fun n => layerMap φ n) (DirectSum.lof k ℕ (Layer P) 0
              (DirectSum.lof k C.Obj (fun c => Tail P c 0 c) b x)))) =
        (φ.app a a).f (DirectSum.component k C.Obj (fun c => Tail P c 0 c) a
          (DirectSum.component k ℕ (Layer P) 0 (DirectSum.lof k ℕ (Layer P) 0
            (DirectSum.lof k C.Obj (fun c => Tail P c 0 c) b x))))
      rw [DirectSum.lmap_lof, DirectSum.component.lof_self, DirectSum.component.lof_self]
      change DirectSum.component k C.Obj (fun c => Tail Q c 0 c) a
          (DirectSum.lmap (fun c => tailMap φ c 0 c)
            (DirectSum.lof k C.Obj (fun c => Tail P c 0 c) b x)) = _
      rw [DirectSum.lmap_lof]
      by_cases hba : b = a
      · subst hba
        rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
        rfl
      · rw [DirectSum.component.of, DirectSum.component.of, dite_eq_right hba, dite_eq_right hba,
          map_zero]
    | succ n =>
      change projectZero Q a (Trace.map φ (GComplex.sumIncl (layerComplex P) (n + 1) y)) =
        (φ.app a a).f (projectZero P a (GComplex.sumIncl (layerComplex P) (n + 1) y))
      rw [nat_sumIncl_eq_lof]
      change DirectSum.component k C.Obj (fun c => Tail Q c 0 c) a
          (DirectSum.component k ℕ (Layer Q) 0
            (DirectSum.lmap (fun n => layerMap φ n) (DirectSum.lof k ℕ (Layer P) (n + 1) y))) =
        (φ.app a a).f (DirectSum.component k C.Obj (fun c => Tail P c 0 c) a
          (DirectSum.component k ℕ (Layer P) 0 (DirectSum.lof k ℕ (Layer P) (n + 1) y)))
      rw [DirectSum.lmap_lof, DirectSum.component.of, DirectSum.component.of,
        dite_eq_right (Nat.succ_ne_zero n), dite_eq_right (Nat.succ_ne_zero n),
        map_zero, map_zero, map_zero])

end ReducedLettersAndNormalizedTrace

section RawComplexFunctoriality

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Bigraded internal chain map on an unnormalized bar tail induced by a bimodule morphism. -/
def rawTailMapHom {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (a : C.Obj)
    (n : ℕ) (c : C.Obj) :
    GComplex.Hom (barT (P.left a) n c) (barT (Q.left a) n c) where
  f := mapT false (L := P.left a) (L' := Q.left a) (fun d => (φ.app a d).f) n c
  comm := LinearMap.ext fun t => by
    have h := mapT_d false (L := P.left a) (L' := Q.left a)
      (fun d => (φ.app a d).f) (fun _ => 0)
      (fun d x => by
        simp only [sg_false, one_smul, LinearMap.zero_apply]
        exact sub_eq_zero.mpr ((φ.app a d).comm_apply x).symm) n c t
    rw [mapT_zero] at h
    simpa only [LinearMap.comp_apply, sg_false, one_smul] using (sub_eq_zero.mp h).symm
  deg_le h q t ht := by
    have h1 := mapT_bideg false 0 0 (L := P.left a) (L' := Q.left a)
      (fun d => (φ.app a d).f)
      (fun d h' q' x hx => by
        rw [add_zero, add_zero]
        exact (φ.app a d).deg_le h' q' hx) n c h q t ht
    rw [add_zero, add_zero] at h1
    exact h1

/-- Bigraded internal chain map on a raw cyclic layer induced by a bimodule morphism. -/
def rawLayerMapHom {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (n : ℕ) :
    GComplex.Hom (rawLayerComplex P n) (rawLayerComplex Q n) :=
  GComplex.sumLiftHom fun a =>
    (GComplex.sumInclHom (fun a => barT (Q.left a) n a) a).comp (rawTailMapHom φ a n a)

/-- Bigraded internal chain map on `rawInternalComplex` induced by a bimodule morphism. -/
def rawInternalMapHom {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) :
    GComplex.Hom (rawInternalComplex P) (rawInternalComplex Q) :=
  GComplex.sumLiftHom fun n =>
    (GComplex.sumInclHom (rawLayerComplex Q) n).comp (rawLayerMapHom φ n)

/-- Action of `rawLayerMapHom` on a positive-length raw cyclic generator. -/
theorem rawLayerMapHom_rawGen {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    (n : ℕ) (a b : C.Obj) (f : (C.Hom b a).V) (x : (barT (P.left a) n b).V) :
    (rawLayerMapHom φ (n + 1)).f (rawGen P n a b f x) =
      rawGen Q n a b f ((rawTailMapHom φ a n b).f x) := by
  change (rawLayerMapHom φ (n + 1)).f
      (GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a
        (barGen C (barT (P.left a) n) a b f x)) = _
  rw [rawLayerMapHom, GComplex.sumLiftHom_incl]
  change GComplex.sumIncl (fun a => barT (Q.left a) (n + 1) a) a
      (mapStep false (mapT false (L := P.left a) (L' := Q.left a) (fun d => (φ.app a d).f) n)
        a (barGen C (barT (P.left a) n) a b f x)) = _
  rw [mapStep_gen]
  rfl

/-- `rawRightTail` is strictly natural in strict bimodule morphisms. -/
theorem rawRightTail_natural {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    (a b : C.Obj) (n : ℕ) (c : C.Obj)
    (x : (barT (P.left b) n c).V) (f : (C.Hom a b).V) :
    (rawTailMapHom φ a n c).f (rawRightTail P a b n c x f) =
      rawRightTail Q a b n c ((rawTailMapHom φ b n c).f x) f := by
  change mapT false (L := P.left a) (L' := Q.left a) (fun d => (φ.app a d).f) n c
      (mapT false (L := P.left b) (L' := P.left a) (fun d => ((P.right d).actR a b).flip f) n c x) =
    mapT false (L := Q.left b) (L' := Q.left a) (fun d => ((Q.right d).actR a b).flip f) n c
      (mapT false (L := P.left b) (L' := Q.left b) (fun d => (φ.app b d).f) n c x)
  rw [mapT_comp, mapT_comp]
  have hfun : (fun d => (φ.app a d).f ∘ₗ ((P.right d).actR a b).flip f) =
      (fun d => ((Q.right d).actR a b).flip f ∘ₗ (φ.app b d).f) :=
    funext fun d => LinearMap.ext fun y => φ.natural_right a b d y f
  exact congrArg (fun g => mapT false (L := P.left b) (L' := Q.left a) g n c x) hfun

/-- `rawRotate` is strictly natural in strict bimodule morphisms. -/
theorem rawRotate_natural {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    (n : ℕ) (a b : C.Obj) (z : (C.Hom b a).V ⊗[k] (barT (P.left a) n b).V) :
    (rawTailMapHom φ b n b).f (rawRotate P n a b z) =
      rawRotate Q n a b (((GComplex.Hom.id (C.Hom b a)).tensorMap
        (rawTailMapHom φ a n b)).f z) := by
  let lhs : ((C.Hom b a).tensor (barT (P.left a) n b)).V →ₗ[k] (barT (Q.left b) n b).V :=
    (rawTailMapHom φ b n b).f ∘ₗ rawRotate P n a b
  let rhs : ((C.Hom b a).tensor (barT (P.left a) n b)).V →ₗ[k] (barT (Q.left b) n b).V :=
    rawRotate Q n a b ∘ₗ ((GComplex.Hom.id (C.Hom b a)).tensorMap (rawTailMapHom φ a n b)).f
  suffices h : lhs = rhs from LinearMap.congr_fun h z
  refine GComplex.tensor_hom_ext (C.Hom b a) (barT (P.left a) n b)
    fun h₁ q₁ h₂ q₂ f x hf hx => ?_
  have hxQ : (rawTailMapHom φ a n b).f x ∈ (barT (Q.left a) n b).deg h₂ q₂ :=
    (rawTailMapHom φ a n b).deg_le h₂ q₂ hx
  change (rawTailMapHom φ b n b).f (rawRotate P n a b (f ⊗ₜ[k] x)) =
    rawRotate Q n a b (f ⊗ₜ[k] (rawTailMapHom φ a n b).f x)
  rw [rawRotate_tmul P n a b hf hx, rawRotate_tmul Q n a b hf hxQ, map_zsmul,
    rawRightTail_natural φ b a n b x f]

/-- `rawNoncyclic` is strictly natural in strict bimodule morphisms. -/
theorem rawNoncyclic_natural {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (n : ℕ) :
    rawNoncyclic Q n ∘ₗ (rawLayerMapHom φ (n + 1)).f =
      (rawLayerMapHom φ n).f ∘ₗ rawNoncyclic P n := by
  refine GComplex.sum_ext fun a x => ?_
  change rawNoncyclic Q n ((rawLayerMapHom φ (n + 1)).f
      (GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a x)) =
    (rawLayerMapHom φ n).f (rawNoncyclic P n
      (GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a x))
  rw [rawNoncyclic_incl, rawLayerMapHom, rawLayerMapHom, GComplex.sumLiftHom_incl,
    GComplex.sumLiftHom_incl]
  change rawNoncyclic Q n (GComplex.sumIncl (fun a => barT (Q.left a) (n + 1) a) a
      ((rawTailMapHom φ a (n + 1) a).f x)) =
    GComplex.sumIncl (fun a => barT (Q.left a) n a) a
      ((rawTailMapHom φ a n a).f (barFace (P.left a) n a x))
  rw [rawNoncyclic_incl]
  refine congrArg (GComplex.sumIncl (fun a => barT (Q.left a) n a) a) ?_
  have hf := mapT_face false (L := P.left a) (L' := Q.left a)
    (fun d => (φ.app a d).f) (fun d d' g y => φ.natural_left a d d' g y) n a x
  change barFace (Q.left a) n a
      (mapT false (L := P.left a) (L' := Q.left a) (fun d => (φ.app a d).f) (n + 1) a x) =
    mapT false (L := P.left a) (L' := Q.left a) (fun d => (φ.app a d).f) n a
      (barFace (P.left a) n a x)
  simpa only [sg_false, one_smul] using hf.symm

/-- `rawCyclic` is strictly natural in strict bimodule morphisms. -/
theorem rawCyclic_natural {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (n : ℕ) :
    rawCyclic Q n ∘ₗ (rawLayerMapHom φ (n + 1)).f =
      (rawLayerMapHom φ n).f ∘ₗ rawCyclic P n := by
  refine rawPositive_ext P n fun a b f x => ?_
  change rawCyclic Q n ((rawLayerMapHom φ (n + 1)).f (rawGen P n a b f x)) =
    (rawLayerMapHom φ n).f (rawCyclic P n (rawGen P n a b f x))
  rw [rawLayerMapHom_rawGen, rawCyclic_gen, rawCyclic_gen, map_neg, rawLayerMapHom,
    GComplex.sumLiftHom_incl]
  change -GComplex.sumIncl (fun b => barT (Q.left b) n b) b
      (rawRotate Q n a b (f ⊗ₜ[k] (rawTailMapHom φ a n b).f x)) =
    -GComplex.sumIncl (fun b => barT (Q.left b) n b) b
      ((rawTailMapHom φ b n b).f (rawRotate P n a b (f ⊗ₜ[k] x)))
  exact congrArg (fun u => -GComplex.sumIncl (fun b => barT (Q.left b) n b) b u)
    (rawRotate_natural φ n a b (f ⊗ₜ[k] x)).symm

/-- `rawBoundary` is strictly natural in strict bimodule morphisms. -/
theorem rawBoundary_natural {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) :
    rawBoundary Q ∘ₗ (rawInternalMapHom φ).f = (rawInternalMapHom φ).f ∘ₗ rawBoundary P := by
  refine GComplex.sum_ext fun n x => ?_
  cases n with
  | zero =>
    change rawBoundary Q ((rawInternalMapHom φ).f (GComplex.sumIncl (rawLayerComplex P) 0 x)) =
      (rawInternalMapHom φ).f (rawBoundary P (GComplex.sumIncl (rawLayerComplex P) 0 x))
    rw [rawBoundary_incl_zero, map_zero, rawInternalMapHom, GComplex.sumLiftHom_incl]
    exact rawBoundary_incl_zero Q _
  | succ n =>
    change rawBoundary Q ((rawInternalMapHom φ).f
        (GComplex.sumIncl (rawLayerComplex P) (n + 1) x)) =
      (rawInternalMapHom φ).f (rawBoundary P (GComplex.sumIncl (rawLayerComplex P) (n + 1) x))
    rw [rawBoundary_incl_succ, rawInternalMapHom, GComplex.sumLiftHom_incl,
      GComplex.sumLiftHom_incl]
    change rawBoundary Q (GComplex.sumIncl (rawLayerComplex Q) (n + 1)
        ((rawLayerMapHom φ (n + 1)).f x)) =
      GComplex.sumIncl (rawLayerComplex Q) n ((rawLayerMapHom φ n).f (rawBoundaryLayer P n x))
    rw [rawBoundary_incl_succ]
    refine congrArg (GComplex.sumIncl (rawLayerComplex Q) n) ?_
    change rawNoncyclic Q n ((rawLayerMapHom φ (n + 1)).f x) +
        rawCyclic Q n ((rawLayerMapHom φ (n + 1)).f x) =
      (rawLayerMapHom φ n).f (rawNoncyclic P n x + rawCyclic P n x)
    rw [map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun (rawNoncyclic_natural φ n) x)
      (LinearMap.congr_fun (rawCyclic_natural φ n) x)

/-- Strict bigraded chain map of unnormalized cyclic Hochschild complexes induced by a bimodule
morphism. -/
def rawComplexMapHom {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) :
    GComplex.Hom (rawComplex P) (rawComplex Q) where
  f := (rawInternalMapHom φ).f
  comm := by
    change (rawInternalMapHom φ).f ∘ₗ ((rawInternalComplex P).d + rawBoundary P) =
      ((rawInternalComplex Q).d + rawBoundary Q) ∘ₗ (rawInternalMapHom φ).f
    rw [LinearMap.comp_add, LinearMap.add_comp, (rawInternalMapHom φ).comm,
      rawBoundary_natural φ]
  deg_le := (rawInternalMapHom φ).deg_le

/-- `rawComplexMapHom` preserves identities strictly. -/
theorem rawComplexMapHom_id (P : Bimodule C C) :
    rawComplexMapHom (Bimodule.Hom.id P) = GComplex.Hom.id (rawComplex P) :=
  GComplex.Hom.ext (GComplex.sum_ext fun n x => by
    change (rawInternalMapHom (Bimodule.Hom.id P)).f (GComplex.sumIncl (rawLayerComplex P) n x) =
      GComplex.sumIncl (rawLayerComplex P) n x
    rw [rawInternalMapHom, GComplex.sumLiftHom_incl]
    refine congrArg (GComplex.sumIncl (rawLayerComplex P) n) ?_
    refine LinearMap.congr_fun (GComplex.sum_ext (A := fun a => barT (P.left a) n a)
      (f := (rawLayerMapHom (Bimodule.Hom.id P) n).f) (g := LinearMap.id) fun a y => ?_) x
    change (rawLayerMapHom (Bimodule.Hom.id P) n).f
        (GComplex.sumIncl (fun a => barT (P.left a) n a) a y) = _
    rw [rawLayerMapHom, GComplex.sumLiftHom_incl]
    exact congrArg (GComplex.sumIncl (fun a => barT (P.left a) n a) a)
      (mapT_id (L := P.left a) n a y))

/-- `rawComplexMapHom` preserves composition of strict bimodule morphisms. -/
theorem rawComplexMapHom_comp {P Q R : Bimodule C C}
    (ψ : Bimodule.Hom Q R) (φ : Bimodule.Hom P Q) :
    rawComplexMapHom (ψ.comp φ) = (rawComplexMapHom ψ).comp (rawComplexMapHom φ) :=
  GComplex.Hom.ext (GComplex.sum_ext fun n x => by
    change (rawInternalMapHom (ψ.comp φ)).f (GComplex.sumIncl (rawLayerComplex P) n x) =
      (rawInternalMapHom ψ).f ((rawInternalMapHom φ).f (GComplex.sumIncl (rawLayerComplex P) n x))
    rw [rawInternalMapHom, rawInternalMapHom, rawInternalMapHom,
      GComplex.sumLiftHom_incl, GComplex.sumLiftHom_incl]
    change GComplex.sumIncl (rawLayerComplex R) n ((rawLayerMapHom (ψ.comp φ) n).f x) =
      (GComplex.sumLiftHom fun n =>
        (GComplex.sumInclHom (rawLayerComplex R) n).comp (rawLayerMapHom ψ n)).f
        (GComplex.sumIncl (rawLayerComplex Q) n ((rawLayerMapHom φ n).f x))
    rw [GComplex.sumLiftHom_incl]
    refine congrArg (GComplex.sumIncl (rawLayerComplex R) n) ?_
    refine LinearMap.congr_fun (GComplex.sum_ext (A := fun a => barT (P.left a) n a)
      (f := (rawLayerMapHom (ψ.comp φ) n).f)
      (g := (rawLayerMapHom ψ n).f ∘ₗ (rawLayerMapHom φ n).f) fun a y => ?_) x
    change (rawLayerMapHom (ψ.comp φ) n).f
        (GComplex.sumIncl (fun a => barT (P.left a) n a) a y) =
      (rawLayerMapHom ψ n).f ((rawLayerMapHom φ n).f
        (GComplex.sumIncl (fun a => barT (P.left a) n a) a y))
    rw [rawLayerMapHom, rawLayerMapHom, rawLayerMapHom,
      GComplex.sumLiftHom_incl, GComplex.sumLiftHom_incl]
    change GComplex.sumIncl (fun a => barT (R.left a) n a) a
        ((rawTailMapHom (ψ.comp φ) a n a).f y) =
      (GComplex.sumLiftHom fun a =>
        (GComplex.sumInclHom (fun a => barT (R.left a) n a) a).comp (rawTailMapHom ψ a n a)).f
        (GComplex.sumIncl (fun a => barT (Q.left a) n a) a ((rawTailMapHom φ a n a).f y))
    rw [GComplex.sumLiftHom_incl]
    exact congrArg (GComplex.sumIncl (fun a => barT (R.left a) n a) a)
      (mapT_comp false false (L := P.left a) (L' := Q.left a) (L'' := R.left a)
        (fun d => (ψ.app a d).f) (fun d => (φ.app a d).f) n a y).symm)

/-- Length-zero coefficient inclusion as a bigraded chain map into `rawComplex P`. -/
def rawInsertZeroHom (P : Bimodule C C) (a : C.Obj) :
    GComplex.Hom (P.obj a a) (rawComplex P) where
  f := GComplex.sumIncl (rawLayerComplex P) 0 ∘ₗ GComplex.sumIncl (fun b => barT (P.left b) 0 b) a
  comm := LinearMap.ext fun x => by
    change GComplex.sumIncl (rawLayerComplex P) 0
        (GComplex.sumIncl (fun b => barT (P.left b) 0 b) a ((P.obj a a).d x)) =
      ((rawInternalComplex P).d + rawBoundary P)
        (GComplex.sumIncl (rawLayerComplex P) 0
          (GComplex.sumIncl (fun b => barT (P.left b) 0 b) a x))
    rw [LinearMap.add_apply, GComplex.sum_d_incl, GComplex.sum_d_incl, rawBoundary_incl_zero,
      add_zero]
    rfl
  deg_le h q x hx :=
    GComplex.sumIncl_mem (rawLayerComplex P) 0
      (GComplex.sumIncl_mem (fun b => barT (P.left b) 0 b) a hx)

/-- `rawInsertZeroHom` is strictly natural with respect to `rawComplexMapHom`. -/
theorem rawComplexMapHom_rawInsertZero {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (a : C.Obj) :
    (rawComplexMapHom φ).comp (rawInsertZeroHom P a) =
      (rawInsertZeroHom Q a).comp (φ.app a a) :=
  GComplex.Hom.ext (LinearMap.ext fun x => by
    change (rawInternalMapHom φ).f (GComplex.sumIncl (rawLayerComplex P) 0
        (GComplex.sumIncl (fun b => barT (P.left b) 0 b) a x)) =
      GComplex.sumIncl (rawLayerComplex Q) 0
        (GComplex.sumIncl (fun b => barT (Q.left b) 0 b) a ((φ.app a a).f x))
    rw [rawInternalMapHom, GComplex.sumLiftHom_incl]
    exact congrArg (GComplex.sumIncl (rawLayerComplex Q) 0)
      (GComplex.sumLiftHom_incl (fun b =>
        (GComplex.sumInclHom (fun b => barT (Q.left b) 0 b) b).comp (rawTailMapHom φ b 0 b)) a x))

/-- Bundled Section-3 package unifying normalized cyclic trace modules, internal differentials,
total bigradings, unnormalized cyclic Hochschild complexes, length-zero retracts, and twisted
variants for an endobimodule `P` with twist `T`. -/
structure StrictCyclicTraceInternalPackage (C : DGCat k) where
  /-- Endobimodule coefficient. -/
  P : Bimodule C C
  /-- Strict dg endofunctor twist. -/
  T : DGFunctor C C
  /-- Normalized internal complex of `P`. -/
  internal : GComplex k
  /-- Normalized internal complex of `P.twist T`. -/
  twistedInternal : GComplex k
  /-- Full unnormalized cyclic Hochschild complex of `P`. -/
  raw : GComplex k
  /-- Full unnormalized cyclic Hochschild complex of `P.twist T`. -/
  twistedRaw : GComplex k
  /-- Length-zero normalized insertion/projection retract at every object. -/
  zeroRetract : ∀ a : C.Obj,
    (internalProjectZeroHom P a).comp (internalInsertZeroHom P a) = GComplex.Hom.id (P.obj a a)
  /-- Twisted length-zero normalized insertion/projection retract at every object. -/
  twistedZeroRetract : ∀ a : C.Obj,
    (internalProjectZeroHom (P.twist T) a).comp (internalInsertZeroHom (P.twist T) a) =
      GComplex.Hom.id (P.obj a (T.obj a))
  /-- Internal bigrading direct-sum decomposition on `Chains P`. -/
  gradingInternal : DirectSum.IsInternal (fun p : ℤ × ℤ => degree P p.1 p.2)
  /-- Off-diagonal reduced bar letters are quasi-isomorphic to Hom complexes. -/
  offDiagReduceQuasiIso : ∀ {a b : C.Obj}, a ≠ b → (reduceHom C a b).QuasiIso

/-- Canonical construction of `StrictCyclicTraceInternalPackage` for `(P, T)`. -/
def StrictCyclicTraceInternalPackage.mkOfTwist (P : Bimodule C C) (T : DGFunctor C C) :
    StrictCyclicTraceInternalPackage C where
  P := P
  T := T
  internal := internalComplex P
  twistedInternal := internalComplex (P.twist T)
  raw := rawComplex P
  twistedRaw := rawComplex (P.twist T)
  zeroRetract := projectZeroHom_comp_insertZeroHom P
  twistedZeroRetract := projectZeroHom_comp_insertZeroHom (P.twist T)
  gradingInternal := degree_isInternal P
  offDiagReduceQuasiIso := reduceHom_quasiIso_of_ne C

end RawComplexFunctoriality

/-! ## 4. Raw-to-Normalized Trace Projection & Internal Bar Shuffle -/

section TraceNormalizationChainMap

variable {k : Type} [CommRing k] {C : DGCat k}

/-- `normalizeTail` commutes with the internal differential on every bar length. -/
theorem normalizeTail_comm_d (P : Bimodule C C) (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj),
      normalizeTail P a n c ∘ₗ (barT (P.left a) n c).d =
        tailD P a n c ∘ₗ normalizeTail P a n c
  | 0, _ => rfl
  | n + 1, c => by
    classical
    refine barStep_ext fun b f x => ?_
    have ih := LinearMap.congr_fun (normalizeTail_comm_d P a n b) x
    change normalizeTail P a (n + 1) c
        ((barStep C (barT (P.left a) n) c).d (barGen C (barT (P.left a) n) c b f x)) =
      tailD P a (n + 1) c (normalizeTail P a (n + 1) c (barGen C (barT (P.left a) n) c b f x))
    rw [barStep_d_gen, map_sub, map_neg, normalizeTail_gen, normalizeTail_gen, normalizeTail_gen]
    change -DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail P a n b) b
          (reduce C b c ((C.Hom b c).d f) ⊗ₜ[k] normalizeTail P a n b x) -
        DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail P a n b) b
          (reduce C b c ((C.Hom b c).sgn f) ⊗ₜ[k]
            normalizeTail P a n b ((barT (P.left a) n b).d x)) =
      DirectSum.lmap (fun b =>
          tensorInternal (-reducedD C b c) (-reducedParity C b c) (tailD P a n b))
        (DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail P a n b) b
          (reduce C b c f ⊗ₜ[k] normalizeTail P a n b x))
    rw [DirectSum.lmap_lof]
    change -DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail P a n b) b
          (reduce C b c ((C.Hom b c).d f) ⊗ₜ[k] normalizeTail P a n b x) -
        DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail P a n b) b
          (reduce C b c ((C.Hom b c).sgn f) ⊗ₜ[k]
            normalizeTail P a n b ((barT (P.left a) n b).d x)) =
      DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail P a n b) b
        ((-reducedD C b c) (reduce C b c f) ⊗ₜ[k] normalizeTail P a n b x +
          (-reducedParity C b c) (reduce C b c f) ⊗ₜ[k] tailD P a n b (normalizeTail P a n b x))
    rw [map_add, LinearMap.neg_apply, LinearMap.neg_apply, reducedD_reduce, reducedParity_reduce,
      TensorProduct.neg_tmul, TensorProduct.neg_tmul, map_neg, map_neg, ← sub_eq_add_neg]
    exact congrArg (fun z => -DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail P a n b) b
          (reduce C b c ((C.Hom b c).d f) ⊗ₜ[k] normalizeTail P a n b x) -
        DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail P a n b) b
          (reduce C b c ((C.Hom b c).sgn f) ⊗ₜ[k] z)) ih

/-- `normalizeTail` preserves the total bigrading on every bar length. -/
theorem normalizeTail_mem (P : Bimodule C C) (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj) {h q : ℤ} {x : (barT (P.left a) n c).V},
      x ∈ (barT (P.left a) n c).deg h q →
        normalizeTail P a n c x ∈ (normalizedTail P a n c).deg h q
  | 0, c, h, q, x, hx => by
    rw [normalizedTail_degree_zero]
    exact hx
  | n + 1, c, h, q, x, hx => by
    refine barStep_deg_le (W := barT (P.left a) n)
      (S := ((normalizedTail P a (n + 1) c).deg h q).comap (normalizeTail P a (n + 1) c))
      (fun b h₁ q₁ f y hf hy => ?_) hx
    change normalizeTail P a (n + 1) c (barGen C (barT (P.left a) n) c b f y) ∈
      (normalizedTail P a (n + 1) c).deg h q
    rw [normalizeTail_gen]
    have hpre := prepend_mem P a n b c hf (normalizeTail_mem P a n b hy)
    have hh : (h₁ + 1) + (h - h₁) - 1 = h := by omega
    have hq' : q₁ + (q - q₁) = q := by omega
    rwa [hh, hq'] at hpre

/-- Slotwise raw-to-normalized tail projection as a bigraded internal chain map. -/
def normalizeTailHom (P : Bimodule C C) (a : C.Obj) (n : ℕ) (c : C.Obj) :
    GComplex.Hom (barT (P.left a) n c) (normalizedTail P a n c) where
  f := normalizeTail P a n c
  comm := by
    rw [normalizedTail_d]
    exact normalizeTail_comm_d P a n c
  deg_le _ _ _ hx := normalizeTail_mem P a n c hx

/-- Raw-to-normalized layer projection as a bigraded internal chain map. -/
def normalizeLayerHom (P : Bimodule C C) (n : ℕ) :
    GComplex.Hom (rawLayerComplex P n) (layerComplex P n) where
  f := normalizeLayer P n
  comm := by
    classical
    dsimp only [layerComplex]
    refine GComplex.sum_ext fun a x => ?_
    change normalizeLayer P n ((rawLayerComplex P n).d
        (GComplex.sumIncl (fun a => barT (P.left a) n a) a x)) =
      (GComplex.sum C.Obj fun a => normalizedTail P a n a).d
        (normalizeLayer P n (GComplex.sumIncl (fun a => barT (P.left a) n a) a x))
    rw [GComplex.sum_d_incl, normalizeLayer_incl, normalizeLayer_incl]
    change GComplex.sumIncl (fun a => normalizedTail P a n a) a
        ((normalizeTailHom P a n a).f ((barT (P.left a) n a).d x)) =
      (GComplex.sum C.Obj fun a => normalizedTail P a n a).d
        (GComplex.sumIncl (fun a => normalizedTail P a n a) a ((normalizeTailHom P a n a).f x))
    rw [GComplex.sum_d_incl, (normalizeTailHom P a n a).comm_apply]
  deg_le h q x hx := by
    classical
    dsimp only [layerComplex]
    refine GComplex.sum_deg_le (A := fun a => barT (P.left a) n a)
      (S := ((GComplex.sum C.Obj fun a => normalizedTail P a n a).deg h q).comap
        (normalizeLayer P n)) (fun a y hy => ?_) hx
    change normalizeLayer P n (GComplex.sumIncl (fun a => barT (P.left a) n a) a y) ∈
      (GComplex.sum C.Obj fun a => normalizedTail P a n a).deg h q
    rw [normalizeLayer_incl]
    exact GComplex.sumIncl_mem (fun a => normalizedTail P a n a) a (normalizeTail_mem P a n a hy)

/-- Full raw-to-normalized projection `Trace.normalize` upgraded to a surjective bigraded internal
chain map `rawInternalComplex P → internalComplex P`. -/
def normalizeInternalHom (P : Bimodule C C) :
    GComplex.Hom (rawInternalComplex P) (internalComplex P) where
  f := normalize P
  comm := by
    dsimp only [internalComplex]
    refine GComplex.sum_ext fun n x => ?_
    change normalize P ((rawInternalComplex P).d (GComplex.sumIncl (rawLayerComplex P) n x)) =
      (GComplex.sum ℕ (layerComplex P)).d (normalize P (GComplex.sumIncl (rawLayerComplex P) n x))
    rw [GComplex.sum_d_incl, nat_sumIncl_eq_lof (rawLayerComplex P),
      nat_sumIncl_eq_lof (rawLayerComplex P)]
    change DirectSum.lmap (fun n => normalizeLayer P n)
        (DirectSum.lof k ℕ (RawLayer P) n ((rawLayerComplex P n).d x)) =
      (GComplex.sum ℕ (layerComplex P)).d (DirectSum.lmap (fun n => normalizeLayer P n)
        (DirectSum.lof k ℕ (RawLayer P) n x))
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof, layer_lof_eq_sumIncl P, layer_lof_eq_sumIncl P,
      GComplex.sum_d_incl]
    exact congrArg (GComplex.sumIncl (layerComplex P) n) ((normalizeLayerHom P n).comm_apply x)
  deg_le h q x hx := by
    dsimp only [internalComplex]
    refine GComplex.sum_deg_le (A := rawLayerComplex P)
      (S := ((GComplex.sum ℕ (layerComplex P)).deg h q).comap (normalize P))
      (fun n y hy => ?_) hx
    change normalize P (GComplex.sumIncl (rawLayerComplex P) n y) ∈
      (GComplex.sum ℕ (layerComplex P)).deg h q
    rw [nat_sumIncl_eq_lof (rawLayerComplex P)]
    change DirectSum.lmap (fun n => normalizeLayer P n) (DirectSum.lof k ℕ (RawLayer P) n y) ∈
      (GComplex.sum ℕ (layerComplex P)).deg h q
    rw [DirectSum.lmap_lof, layer_lof_eq_sumIncl P]
    exact GComplex.sumIncl_mem (layerComplex P) n ((normalizeLayerHom P n).deg_le h q hy)

/-- `normalizeTail` is strictly natural in strict bimodule morphisms. -/
theorem normalizeTail_natural {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj),
      normalizeTail Q a n c ∘ₗ (rawTailMapHom φ a n c).f =
        tailMap φ a n c ∘ₗ normalizeTail P a n c
  | 0, _ => rfl
  | n + 1, c => by
    classical
    refine barStep_ext fun b f x => ?_
    have ih := LinearMap.congr_fun (normalizeTail_natural φ a n b) x
    change normalizeTail Q a (n + 1) c
        (mapStep false (mapT false (L := P.left a) (L' := Q.left a) (fun d => (φ.app a d).f) n)
          c (barGen C (barT (P.left a) n) c b f x)) =
      tailMap φ a (n + 1) c (normalizeTail P a (n + 1) c (barGen C (barT (P.left a) n) c b f x))
    rw [mapStep_gen, normalizeTail_gen, normalizeTail_gen]
    change DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail Q a n b) b
        (reduce C b c f ⊗ₜ[k] normalizeTail Q a n b ((rawTailMapHom φ a n b).f x)) =
      DirectSum.lmap (fun b => TensorProduct.map (LinearMap.id : Reduced C b c →ₗ[k] Reduced C b c)
          (tailMap φ a n b))
        (DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail P a n b) b
          (reduce C b c f ⊗ₜ[k] normalizeTail P a n b x))
    rw [DirectSum.lmap_lof, TensorProduct.map_tmul, LinearMap.id_apply]
    exact congrArg (fun z => DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail Q a n b) b
      (reduce C b c f ⊗ₜ[k] z)) ih

/-- `normalizeInternalHom` is strictly natural in strict bimodule morphisms. -/
theorem normalizeInternalHom_natural {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) :
    (normalizeInternalHom Q).comp (rawInternalMapHom φ) =
      (internalMapHom φ).comp (normalizeInternalHom P) := by
  classical
  refine GComplex.Hom.ext (GComplex.sum_ext fun n x => ?_)
  change normalize Q ((rawInternalMapHom φ).f (GComplex.sumIncl (rawLayerComplex P) n x)) =
    Trace.map φ (normalize P (GComplex.sumIncl (rawLayerComplex P) n x))
  rw [rawInternalMapHom, GComplex.sumLiftHom_incl]
  change normalize Q (GComplex.sumIncl (rawLayerComplex Q) n ((rawLayerMapHom φ n).f x)) =
    Trace.map φ (normalize P (GComplex.sumIncl (rawLayerComplex P) n x))
  rw [nat_sumIncl_eq_lof (rawLayerComplex Q), nat_sumIncl_eq_lof (rawLayerComplex P)]
  change DirectSum.lmap (fun n => normalizeLayer Q n)
      (DirectSum.lof k ℕ (RawLayer Q) n ((rawLayerMapHom φ n).f x)) =
    DirectSum.lmap (fun n => layerMap φ n)
      (DirectSum.lmap (fun n => normalizeLayer P n) (DirectSum.lof k ℕ (RawLayer P) n x))
  rw [DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof]
  refine congrArg (DirectSum.lof k ℕ (Layer Q) n) ?_
  refine LinearMap.congr_fun (GComplex.sum_ext (A := fun a => barT (P.left a) n a)
    (f := normalizeLayer Q n ∘ₗ (rawLayerMapHom φ n).f)
    (g := layerMap φ n ∘ₗ normalizeLayer P n) fun a y => ?_) x
  change normalizeLayer Q n ((rawLayerMapHom φ n).f
      (GComplex.sumIncl (fun a => barT (P.left a) n a) a y)) =
    layerMap φ n (normalizeLayer P n (GComplex.sumIncl (fun a => barT (P.left a) n a) a y))
  rw [rawLayerMapHom, GComplex.sumLiftHom_incl]
  change normalizeLayer Q n (GComplex.sumIncl (fun a => barT (Q.left a) n a) a
      ((rawTailMapHom φ a n a).f y)) =
    layerMap φ n (normalizeLayer P n (GComplex.sumIncl (fun a => barT (P.left a) n a) a y))
  rw [normalizeLayer_incl, normalizeLayer_incl]
  change DirectSum.lof k C.Obj (fun a => Tail Q a n a) a
      (normalizeTail Q a n a ((rawTailMapHom φ a n a).f y)) =
    DirectSum.lmap (fun a => tailMap φ a n a)
      (DirectSum.lof k C.Obj (fun a => Tail P a n a) a (normalizeTail P a n a y))
  rw [DirectSum.lmap_lof]
  exact congrArg (DirectSum.lof k C.Obj (fun a => Tail Q a n a) a)
    (LinearMap.congr_fun (normalizeTail_natural φ a n a) y)

/-- `normalizeInternalHom` carries `rawInsertZeroHom` directly to `internalInsertZeroHom`. -/
theorem normalizeInternalHom_rawInsertZero (P : Bimodule C C) (a : C.Obj) (x : (P.obj a a).V) :
    (normalizeInternalHom P).f ((rawInsertZeroHom P a).f x) =
      (internalInsertZeroHom P a).f x := by
  classical
  change normalize P (GComplex.sumIncl (rawLayerComplex P) 0
      (GComplex.sumIncl (fun b => barT (P.left b) 0 b) a x)) =
    DirectSum.lof k ℕ (Layer P) 0 (DirectSum.lof k C.Obj (fun b => Tail P b 0 b) a x)
  rw [nat_sumIncl_eq_lof (rawLayerComplex P)]
  change DirectSum.lmap (fun n => normalizeLayer P n) (DirectSum.lof k ℕ (RawLayer P) 0
      (GComplex.sumIncl (fun b => barT (P.left b) 0 b) a x)) = _
  rw [DirectSum.lmap_lof, normalizeLayer_incl]
  rfl

/-- `rawBoundaryToNormalized` anticommutes with internal differentials. -/
theorem rawBoundaryToNormalized_anti (P : Bimodule C C) (x : RawChains P) :
    internalD P (rawBoundaryToNormalized P x) =
      -rawBoundaryToNormalized P ((rawInternalComplex P).d x) := by
  rw [← internalComplex_d P]
  change (internalComplex P).d ((normalizeInternalHom P).f (rawBoundary P x)) =
    -((normalizeInternalHom P).f (rawBoundary P ((rawInternalComplex P).d x)))
  rw [← (normalizeInternalHom P).comm_apply]
  have ha := LinearMap.congr_fun (rawBoundary_anti P) x
  change (rawInternalComplex P).d (rawBoundary P x) =
    -rawBoundary P ((rawInternalComplex P).d x) at ha
  rw [ha, map_neg]

/-- `rawBoundaryToNormalized` raises total homological degree by `1` and preserves quantum
degree. -/
theorem rawBoundaryToNormalized_mem (P : Bimodule C C) {h q : ℤ} {x : RawChains P}
    (hx : x ∈ (rawInternalComplex P).deg h q) :
    rawBoundaryToNormalized P x ∈ degree P (h + 1) q :=
  (normalizeInternalHom P).deg_le (h + 1) q (rawBoundary_mem P hx)

/-- `rawBoundaryToNormalized` is strictly natural in strict bimodule morphisms. -/
theorem rawBoundaryToNormalized_natural {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    (x : RawChains P) :
    Trace.map φ (rawBoundaryToNormalized P x) =
      rawBoundaryToNormalized Q ((rawComplexMapHom φ).f x) := by
  change ((internalMapHom φ).comp (normalizeInternalHom P)).f (rawBoundary P x) =
    (normalizeInternalHom Q).f (rawBoundary Q ((rawInternalMapHom φ).f x))
  rw [← normalizeInternalHom_natural φ]
  change (normalizeInternalHom Q).f ((rawInternalMapHom φ).f (rawBoundary P x)) =
    (normalizeInternalHom Q).f (rawBoundary Q ((rawInternalMapHom φ).f x))
  exact congrArg (normalizeInternalHom Q).f (LinearMap.congr_fun (rawBoundary_natural φ) x).symm

/-- `rawBoundaryToNormalized` vanishes on every length-zero raw cyclic tensor. -/
theorem rawBoundaryToNormalized_incl_zero (P : Bimodule C C) (x : RawLayer P 0) :
    rawBoundaryToNormalized P (GComplex.sumIncl (rawLayerComplex P) 0 x) = 0 := by
  change normalize P (rawBoundary P (GComplex.sumIncl (rawLayerComplex P) 0 x)) = 0
  rw [rawBoundary_incl_zero, map_zero]

/-- `rawBoundaryToNormalized` kills any positive-length generator with a leading identity slot. -/
theorem rawBoundaryToNormalized_leading_id (P : Bimodule C C) (n : ℕ) (a : C.Obj)
    (x : (barT (P.left a) n a).V) :
    rawBoundaryToNormalized P
      (GComplex.sumIncl (rawLayerComplex P) (n + 1) (rawGen P n a a (C.id a) x)) = 0 := by
  classical
  change normalize P (rawBoundary P
      (GComplex.sumIncl (rawLayerComplex P) (n + 1) (rawGen P n a a (C.id a) x))) = 0
  rw [rawBoundary_incl_succ, nat_sumIncl_eq_lof (rawLayerComplex P)]
  change DirectSum.lmap (fun m => normalizeLayer P m) (DirectSum.lof k ℕ (RawLayer P) n
      (rawBoundaryLayer P n (rawGen P n a a (C.id a) x))) = 0
  rw [DirectSum.lmap_lof, normalizeLayer_boundary_leading_id, map_zero]

end TraceNormalizationChainMap

section NoncyclicComplexAndCyclicShuffle

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- `rawNoncyclicTotal` squares to zero on the full raw cyclic tensor module. -/
theorem rawNoncyclicTotal_sq (P : Bimodule C C) :
    rawNoncyclicTotal P ∘ₗ rawNoncyclicTotal P = 0 := by
  refine GComplex.sum_ext fun n x => ?_
  rcases n with _ | _ | n
  · simp only [LinearMap.comp_apply, rawNoncyclicTotal_incl_zero, map_zero, LinearMap.zero_apply]
  · simp only [LinearMap.comp_apply, rawNoncyclicTotal_incl_succ, rawNoncyclicTotal_incl_zero,
      LinearMap.zero_apply]
  · simp only [LinearMap.comp_apply, rawNoncyclicTotal_incl_succ, rawNoncyclic_sq, map_zero,
      LinearMap.zero_apply]

/-- `rawNoncyclicTotal` anticommutes with the internal differential on all lengths. -/
theorem rawNoncyclicTotal_anti (P : Bimodule C C) :
    (rawInternalComplex P).d ∘ₗ rawNoncyclicTotal P =
      -(rawNoncyclicTotal P ∘ₗ (rawInternalComplex P).d) := by
  refine GComplex.sum_ext fun n x => ?_
  rcases n with _ | n
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, GComplex.sum_d_incl,
      rawNoncyclicTotal_incl_zero, map_zero, neg_zero]
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, GComplex.sum_d_incl,
      rawNoncyclicTotal_incl_succ, rawNoncyclic_anti, map_neg]

/-- `rawNoncyclicTotal` has bidegree `(1, 0)` on `rawInternalComplex P`. -/
theorem rawNoncyclicTotal_mem (P : Bimodule C C) {h q : ℤ} {x : RawChains P}
    (hx : x ∈ (rawInternalComplex P).deg h q) :
    rawNoncyclicTotal P x ∈ (rawInternalComplex P).deg (h + 1) q := by
  refine GComplex.sum_deg_le (A := rawLayerComplex P)
    (S := ((rawInternalComplex P).deg (h + 1) q).comap (rawNoncyclicTotal P))
    (fun n y hy => ?_) hx
  rcases n with _ | n
  · change rawNoncyclicTotal P (GComplex.sumIncl (rawLayerComplex P) 0 y) ∈
      (rawInternalComplex P).deg (h + 1) q
    rw [rawNoncyclicTotal_incl_zero]
    exact zero_mem _
  · change rawNoncyclicTotal P (GComplex.sumIncl (rawLayerComplex P) (n + 1) y) ∈
      (rawInternalComplex P).deg (h + 1) q
    rw [rawNoncyclicTotal_incl_succ]
    exact GComplex.sumIncl_mem (rawLayerComplex P) n (rawNoncyclic_mem P n hy)

/-- The noncyclic raw differential `(rawInternalComplex P).d + rawNoncyclicTotal P` squares to
zero. -/
theorem rawNoncyclicTotalD_sq (P : Bimodule C C) :
    ((rawInternalComplex P).d + rawNoncyclicTotal P) ∘ₗ
      ((rawInternalComplex P).d + rawNoncyclicTotal P) = 0 := by
  refine GComplex.sum_ext fun n x => ?_
  rcases n with _ | _ | n
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, GComplex.sum_d_incl,
      rawNoncyclicTotal_incl_zero, add_zero, GComplex.d_d, map_zero, LinearMap.zero_apply]
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, GComplex.sum_d_incl,
      rawNoncyclicTotal_incl_zero, rawNoncyclicTotal_incl_succ, map_add, add_zero, GComplex.d_d,
      map_zero, LinearMap.zero_apply, rawNoncyclic_anti, map_neg, zero_add, add_neg_cancel]
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, GComplex.sum_d_incl,
      rawNoncyclicTotal_incl_succ, map_add, GComplex.d_d, map_zero, LinearMap.zero_apply,
      rawNoncyclic_anti, rawNoncyclic_sq, map_neg, zero_add, add_zero, add_neg_cancel]

/-- The raw cyclic tensor complex equipped with its internal and noncyclic bar differential. -/
def rawNoncyclicComplex (P : Bimodule C C) : GComplex k where
  V := RawChains P
  deg := (rawInternalComplex P).deg
  d := (rawInternalComplex P).d + rawNoncyclicTotal P
  sgn := (rawInternalComplex P).sgn
  isInternal := (rawInternalComplex P).isInternal
  d_sq := rawNoncyclicTotalD_sq P
  d_deg h q _ hx := add_mem ((rawInternalComplex P).d_deg h q _ hx) (rawNoncyclicTotal_mem P hx)
  sgn_deg := (rawInternalComplex P).sgn_deg

/-- The cyclic bar shuffle `rawShuffleInternal` upgrades to a full bigraded chain map of
noncyclic raw cyclic complexes. -/
def rawShuffleNoncyclicHom (P : Bimodule C C) (Q : Bimodule D D) :
    GComplex.Hom ((rawNoncyclicComplex P).tensor (rawNoncyclicComplex Q))
      (rawNoncyclicComplex (P.boxtimes Q)) where
  f := (rawShuffleInternal P Q).f
  comm := TensorProduct.ext' fun (x : RawChains P) (y : RawChains Q) => by
    have hint := (rawShuffleInternal P Q).comm_apply (x ⊗ₜ[k] y)
    have hnon := rawShuffleInternal_noncyclic P Q x y
    change (rawShuffleInternal P Q).f
        ((((rawInternalComplex P).d x + rawNoncyclicTotal P x : RawChains P) ⊗ₜ[k] y) +
          ((rawInternalComplex P).sgn x ⊗ₜ[k]
            ((rawInternalComplex Q).d y + rawNoncyclicTotal Q y : RawChains Q))) =
      (rawInternalComplex (P.boxtimes Q)).d ((rawShuffleInternal P Q).f (x ⊗ₜ[k] y)) +
        rawNoncyclicTotal (P.boxtimes Q) ((rawShuffleInternal P Q).f (x ⊗ₜ[k] y))
    rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, map_add, hnon]
    have hint' : (rawShuffleInternal P Q).f ((rawInternalComplex P).d x ⊗ₜ[k] y) +
        (rawShuffleInternal P Q).f ((rawInternalComplex P).sgn x ⊗ₜ[k] (rawInternalComplex Q).d y) =
        (rawInternalComplex (P.boxtimes Q)).d ((rawShuffleInternal P Q).f (x ⊗ₜ[k] y)) := by
      change (rawShuffleInternal P Q).f
          ((rawInternalComplex P).d x ⊗ₜ[k] y +
            (rawInternalComplex P).sgn x ⊗ₜ[k] (rawInternalComplex Q).d y) = _ at hint
      rwa [map_add] at hint
    rw [← hint']
    abel
  deg_le := (rawShuffleInternal P Q).deg_le

/-- Composite internal chain map sending a tensor of raw cyclic chains to normalized cyclic chains
on `P.boxtimes Q`. -/
def normalizedShuffleFromRaw (P : Bimodule C C) (Q : Bimodule D D) :
    GComplex.Hom ((rawInternalComplex P).tensor (rawInternalComplex Q))
      (internalComplex (P.boxtimes Q)) :=
  (normalizeInternalHom (P.boxtimes Q)).comp (rawShuffleInternal P Q)

/-- On length-zero raw cyclic insertions, `rawShuffleInternal` computes the pure external tensor
of coefficients. -/
theorem rawShuffleInternal_zero_zero (P : Bimodule C C) (Q : Bimodule D D)
    (a : C.Obj) (b : D.Obj) (x : (P.obj a a).V) (y : (Q.obj b b).V) :
    (rawShuffleInternal P Q).f ((rawInsertZeroHom P a).f x ⊗ₜ[k] (rawInsertZeroHom Q b).f y) =
      (rawInsertZeroHom (P.boxtimes Q) (a, b)).f (x ⊗ₜ[k] y) := by
  change (rawShuffleInternal P Q).f
      (GComplex.sumIncl (rawLayerComplex P) 0
          (GComplex.sumIncl (fun a => barT (P.left a) 0 a) a x) ⊗ₜ[k]
        GComplex.sumIncl (rawLayerComplex Q) 0
          (GComplex.sumIncl (fun b => barT (Q.left b) 0 b) b y)) =
    GComplex.sumIncl (rawLayerComplex (P.boxtimes Q)) 0
      (GComplex.sumIncl (fun p => barT ((P.boxtimes Q).left p) 0 p) (a, b) (x ⊗ₜ[k] y))
  rw [rawShuffleInternal_incl P Q 0 0 a b x y, ezInternalHom]
  exact rawBaseHom_incl (P.boxtimes Q) (a, b) 0 (x ⊗ₜ[k] y)

/-- On length-zero raw cyclic insertions, `normalizedShuffleFromRaw` lands directly on
`internalInsertZeroHom` of the external product. -/
theorem normalizedShuffleFromRaw_zero_zero (P : Bimodule C C) (Q : Bimodule D D)
    (a : C.Obj) (b : D.Obj) (x : (P.obj a a).V) (y : (Q.obj b b).V) :
    (normalizedShuffleFromRaw P Q).f
        ((rawInsertZeroHom P a).f x ⊗ₜ[k] (rawInsertZeroHom Q b).f y) =
      (internalInsertZeroHom (P.boxtimes Q) (a, b)).f (x ⊗ₜ[k] y) := by
  change (normalizeInternalHom (P.boxtimes Q)).f
      ((rawShuffleInternal P Q).f ((rawInsertZeroHom P a).f x ⊗ₜ[k] (rawInsertZeroHom Q b).f y)) = _
  rw [rawShuffleInternal_zero_zero, normalizeInternalHom_rawInsertZero]

/-- Bundled Section-4 package unifying surjective raw-to-normalized internal chain projections,
`rawBoundaryToNormalized` anticommutation and leading-identity cancellation, `rawNoncyclicComplex`,
`rawShuffleNoncyclicHom`, and `normalizedShuffleFromRaw`. -/
structure TraceNormalizationShufflePackage (C D : DGCat k) where
  /-- First endobimodule. -/
  P : Bimodule C C
  /-- Second endobimodule. -/
  Q : Bimodule D D
  /-- Surjective internal normalization chain map for `P`. -/
  normP : GComplex.Hom (rawInternalComplex P) (internalComplex P)
  /-- Surjective internal normalization chain map for `Q`. -/
  normQ : GComplex.Hom (rawInternalComplex Q) (internalComplex Q)
  /-- Surjective internal normalization chain map for `P.boxtimes Q`. -/
  normPQ : GComplex.Hom (rawInternalComplex (P.boxtimes Q)) (internalComplex (P.boxtimes Q))
  /-- Surjectivity of `normP`, `normQ`, and `normPQ`. -/
  surj : Function.Surjective normP.f ∧ Function.Surjective normQ.f ∧ Function.Surjective normPQ.f
  /-- Leading-identity vanishing for `rawBoundaryToNormalized P`. -/
  leadingIdZeroP : ∀ n a x,
    rawBoundaryToNormalized P
      (GComplex.sumIncl (rawLayerComplex P) (n + 1) (rawGen P n a a (C.id a) x)) = 0
  /-- Full noncyclic cyclic-shuffle chain map. -/
  noncyclicShuffle : GComplex.Hom ((rawNoncyclicComplex P).tensor (rawNoncyclicComplex Q))
    (rawNoncyclicComplex (P.boxtimes Q))
  /-- Composite raw-to-normalized internal cyclic shuffle. -/
  normalizedShuffle : GComplex.Hom ((rawInternalComplex P).tensor (rawInternalComplex Q))
    (internalComplex (P.boxtimes Q))
  /-- Length-zero evaluation law for `normalizedShuffle`. -/
  normalizedShuffle_zero : ∀ a b x y,
    normalizedShuffle.f ((rawInsertZeroHom P a).f x ⊗ₜ[k] (rawInsertZeroHom Q b).f y) =
      (internalInsertZeroHom (P.boxtimes Q) (a, b)).f (x ⊗ₜ[k] y)

/-- Canonical construction of `TraceNormalizationShufflePackage` for any `(P, Q)`. -/
def TraceNormalizationShufflePackage.mkOfPair (P : Bimodule C C) (Q : Bimodule D D) :
    TraceNormalizationShufflePackage C D where
  P := P
  Q := Q
  normP := normalizeInternalHom P
  normQ := normalizeInternalHom Q
  normPQ := normalizeInternalHom (P.boxtimes Q)
  surj := ⟨normalize_surjective P, normalize_surjective Q, normalize_surjective (P.boxtimes Q)⟩
  leadingIdZeroP := rawBoundaryToNormalized_leading_id P
  noncyclicShuffle := rawShuffleNoncyclicHom P Q
  normalizedShuffle := normalizedShuffleFromRaw P Q
  normalizedShuffle_zero := normalizedShuffleFromRaw_zero_zero P Q

end NoncyclicComplexAndCyclicShuffle

/-! ## 5. Master Strict Bar-Unit & Trace-Normalization Unifying Assembly -/

section MasterAssembly

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Left bar-unit augmentation commutes strictly with raw-to-normalized trace projection and
with `rawBoundaryToNormalized`. -/
theorem leftUnit_trace_normalize_comm (P : Bimodule C C) :
    (normalizeInternalHom P).comp (rawInternalMapHom (leftUnitHom P)) =
      (internalMapHom (leftUnitHom P)).comp (normalizeInternalHom ((diagonal C).tensor P)) ∧
    ∀ x : RawChains ((diagonal C).tensor P),
      Trace.map (leftUnitHom P) (rawBoundaryToNormalized ((diagonal C).tensor P) x) =
        rawBoundaryToNormalized P ((rawComplexMapHom (leftUnitHom P)).f x) :=
  ⟨normalizeInternalHom_natural (leftUnitHom P),
   rawBoundaryToNormalized_natural (leftUnitHom P)⟩

/-- Right bar-unit augmentation commutes strictly with raw-to-normalized trace projection and
with `rawBoundaryToNormalized`. -/
theorem rightUnit_trace_normalize_comm (P : Bimodule C C) :
    (normalizeInternalHom P).comp (rawInternalMapHom (rightUnitHom P)) =
      (internalMapHom (rightUnitHom P)).comp (normalizeInternalHom (P.tensor (diagonal C))) ∧
    ∀ x : RawChains (P.tensor (diagonal C)),
      Trace.map (rightUnitHom P) (rawBoundaryToNormalized (P.tensor (diagonal C)) x) =
        rawBoundaryToNormalized P ((rawComplexMapHom (rightUnitHom P)).f x) :=
  ⟨normalizeInternalHom_natural (rightUnitHom P),
   rawBoundaryToNormalized_natural (rightUnitHom P)⟩

/-- On the diagonal bimodule, the left and right bar units induce identical chain maps on both
`rawComplex` and `internalComplex`. -/
theorem diagonal_unit_trace_eq (C : DGCat k) :
    rawComplexMapHom (leftUnitHom (diagonal C)) = rawComplexMapHom (rightUnitHom (diagonal C)) ∧
    internalMapHom (leftUnitHom (diagonal C)) = internalMapHom (rightUnitHom (diagonal C)) := by
  rw [diagonal_leftUnitHom_eq_rightUnitHom C]
  exact ⟨rfl, rfl⟩

/-- Exterior left- and right-unit associator coherence laws descend to strict chain-map identities
on both `rawComplex` and `internalComplex`. -/
theorem exterior_unit_associator_trace_coherence (P Q : Bimodule C C) :
    (rawComplexMapHom (leftUnitHom (P.tensor Q)) =
      (rawComplexMapHom ((leftUnitHom P).tensor (Hom.id Q))).comp
        (rawComplexMapHom (associatorInvHom (diagonal C) P Q))) ∧
    ((rawComplexMapHom (rightUnitHom (P.tensor Q))).comp
        (rawComplexMapHom (associatorInvHom P Q (diagonal C))) =
      rawComplexMapHom ((Hom.id P).tensor (rightUnitHom Q))) ∧
    (internalMapHom (leftUnitHom (P.tensor Q)) =
      (internalMapHom ((leftUnitHom P).tensor (Hom.id Q))).comp
        (internalMapHom (associatorInvHom (diagonal C) P Q))) ∧
    ((internalMapHom (rightUnitHom (P.tensor Q))).comp
        (internalMapHom (associatorInvHom P Q (diagonal C))) =
      internalMapHom ((Hom.id P).tensor (rightUnitHom Q))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← rawComplexMapHom_comp, leftUnitHom_tensor]
  · rw [← rawComplexMapHom_comp, rightUnitHom_tensor]
  · rw [← internalMapHom_comp, leftUnitHom_tensor]
  · rw [← internalMapHom_comp, rightUnitHom_tensor]

/-- The strict bar-reassociation pentagon descends to strict chain-map pentagon identities on both
`rawComplex` and `internalComplex`. -/
theorem pentagon_trace_coherence (P Q R S : Bimodule C C) :
    ((rawComplexMapHom (associatorHom P Q (R.tensor S))).comp
        (rawComplexMapHom (associatorHom (P.tensor Q) R S)) =
      (rawComplexMapHom ((Hom.id P).tensor (associatorHom Q R S))).comp
        ((rawComplexMapHom (associatorHom P (Q.tensor R) S)).comp
          (rawComplexMapHom ((associatorHom P Q R).tensor (Hom.id S))))) ∧
    ((internalMapHom (associatorHom P Q (R.tensor S))).comp
        (internalMapHom (associatorHom (P.tensor Q) R S)) =
      (internalMapHom ((Hom.id P).tensor (associatorHom Q R S))).comp
        ((internalMapHom (associatorHom P (Q.tensor R) S)).comp
          (internalMapHom ((associatorHom P Q R).tensor (Hom.id S))))) := by
  refine ⟨?_, ?_⟩
  · rw [← rawComplexMapHom_comp, ← rawComplexMapHom_comp, ← rawComplexMapHom_comp,
      associatorHom_pentagon]
  · rw [← internalMapHom_comp, ← internalMapHom_comp, ← internalMapHom_comp,
      associatorHom_pentagon]

/-- Twisting commutes strictly with left-unit trace maps on both `rawComplex` and
`internalComplex`. -/
theorem twisted_leftUnit_trace_coherence (P : Bimodule C C) (T : DGFunctor C C) :
    (rawComplexMapHom (twistHom (leftUnitHom P) T)).comp
        (rawComplexMapHom (leftUnitRestrictTargetIso P T)) =
      rawComplexMapHom (leftUnitHom (P.twist T)) ∧
    (internalMapHom (twistHom (leftUnitHom P) T)).comp
        (internalMapHom (leftUnitRestrictTargetIso P T)) =
      internalMapHom (leftUnitHom (P.twist T)) := by
  refine ⟨?_, ?_⟩
  · rw [← rawComplexMapHom_comp, leftUnitHom_twist]
  · rw [← internalMapHom_comp, leftUnitHom_twist]

/-- External product of twisted bimodules induces a strict chain isomorphism on both `rawComplex`
and `internalComplex` identifying `(P₁.twist T₁).boxtimes (P₂.twist T₂)` with
`(P₁.boxtimes P₂).twist (dgFunctorTensor T₁ T₂)`. -/
theorem boxtimesTwist_trace_iso (P : Bimodule C C) (Q : Bimodule D D)
    (T₁ : DGFunctor C C) (T₂ : DGFunctor D D) :
    ((rawComplexMapHom (boxtimesTwistIso P Q T₁ T₂)).comp
        (rawComplexMapHom (boxtimesTwistIsoInv P Q T₁ T₂)) = GComplex.Hom.id _ ∧
      (rawComplexMapHom (boxtimesTwistIsoInv P Q T₁ T₂)).comp
        (rawComplexMapHom (boxtimesTwistIso P Q T₁ T₂)) = GComplex.Hom.id _) ∧
    ((internalMapHom (boxtimesTwistIso P Q T₁ T₂)).comp
        (internalMapHom (boxtimesTwistIsoInv P Q T₁ T₂)) = GComplex.Hom.id _ ∧
      (internalMapHom (boxtimesTwistIsoInv P Q T₁ T₂)).comp
        (internalMapHom (boxtimesTwistIso P Q T₁ T₂)) = GComplex.Hom.id _) := by
  obtain ⟨h1, h2⟩ := boxtimesTwistIso_inv P Q T₁ T₂
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← rawComplexMapHom_comp, h1, rawComplexMapHom_id]
  · rw [← rawComplexMapHom_comp, h2, rawComplexMapHom_id]
  · rw [← internalMapHom_comp, h1, internalMapHom_id]
  · rw [← internalMapHom_comp, h2, internalMapHom_id]

/-- Single-category master package bundling a strict endobimodule `P` and twist `T` with its
bar-cone package, bar-unit coherence package, cyclic trace internal/raw package, and
normalization-unit commutation laws. -/
structure StrictBarTraceBimoduleMaster (C : DGCat k) where
  /-- Endobimodule coefficient. -/
  P : Bimodule C C
  /-- Strict dg endofunctor twist. -/
  T : DGFunctor C C
  /-- Section-1 cone package for the left bar unit `leftUnitHom P`. -/
  leftUnitCone : StrictBimoduleBarConePackage C C
  /-- Section-2 bar-unit coherence package for the composable pair `(P, P)`. -/
  unitCoherence : StrictBarUnitCoherencePackage C C C
  /-- Section-3 cyclic trace internal/raw package for `(P, T)`. -/
  traceInternal : StrictCyclicTraceInternalPackage C
  /-- Surjective internal normalization chain maps for `P` and `P.twist T`. -/
  normSurj : Function.Surjective (normalizeInternalHom P).f ∧
    Function.Surjective (normalizeInternalHom (P.twist T)).f
  /-- Diagonal left/right unit trace coincidence. -/
  diagTraceEq : rawComplexMapHom (leftUnitHom (diagonal C)) =
      rawComplexMapHom (rightUnitHom (diagonal C)) ∧
    internalMapHom (leftUnitHom (diagonal C)) = internalMapHom (rightUnitHom (diagonal C))
  /-- Twisted left-unit trace coherence. -/
  twistedUnitCoherence :
    (rawComplexMapHom (twistHom (leftUnitHom P) T)).comp
        (rawComplexMapHom (leftUnitRestrictTargetIso P T)) =
      rawComplexMapHom (leftUnitHom (P.twist T)) ∧
    (internalMapHom (twistHom (leftUnitHom P) T)).comp
        (internalMapHom (leftUnitRestrictTargetIso P T)) =
      internalMapHom (leftUnitHom (P.twist T))

/-- Canonical construction of `StrictBarTraceBimoduleMaster` for `(P, T)`. -/
def StrictBarTraceBimoduleMaster.mkOfTwist (P : Bimodule C C) (T : DGFunctor C C) :
    StrictBarTraceBimoduleMaster C where
  P := P
  T := T
  leftUnitCone := StrictBimoduleBarConePackage.ofHom (leftUnitHom P)
  unitCoherence := StrictBarUnitCoherencePackage.mkOfPair P P
  traceInternal := StrictCyclicTraceInternalPackage.mkOfTwist P T
  normSurj := ⟨normalize_surjective P, normalize_surjective (P.twist T)⟩
  diagTraceEq := diagonal_unit_trace_eq C
  twistedUnitCoherence := twisted_leftUnit_trace_coherence P T

/-- Top-level flagship master structure unifying all fifteen `ExoticS4.Lib.Strict` bar-unit,
bimodule-twist, first-factor cone, cyclic trace grading/boundary, raw-to-normalized projection,
and internal cyclic shuffle leaves for a pair of dg categories `(C, D)`. -/
structure StrictBarTraceNormalizationMaster (C D : DGCat k) where
  /-- Master package for the first dg category `C`. -/
  leftMaster : StrictBarTraceBimoduleMaster C
  /-- Master package for the second dg category `D`. -/
  rightMaster : StrictBarTraceBimoduleMaster D
  /-- Section-4 trace normalization & internal cyclic shuffle package for `(leftMaster.P,
  rightMaster.P)`. -/
  shufflePackage : TraceNormalizationShufflePackage C D
  /-- Strict chain isomorphisms identifying the external product of twisted bimodules with
  the product twist on both raw and normalized internal traces. -/
  twistProductTraceIso :
    ((rawComplexMapHom (boxtimesTwistIso leftMaster.P rightMaster.P
          leftMaster.T rightMaster.T)).comp
        (rawComplexMapHom (boxtimesTwistIsoInv leftMaster.P rightMaster.P
          leftMaster.T rightMaster.T)) = GComplex.Hom.id _ ∧
      (rawComplexMapHom (boxtimesTwistIsoInv leftMaster.P rightMaster.P
          leftMaster.T rightMaster.T)).comp
        (rawComplexMapHom (boxtimesTwistIso leftMaster.P rightMaster.P
          leftMaster.T rightMaster.T)) = GComplex.Hom.id _) ∧
    ((internalMapHom (boxtimesTwistIso leftMaster.P rightMaster.P
          leftMaster.T rightMaster.T)).comp
        (internalMapHom (boxtimesTwistIsoInv leftMaster.P rightMaster.P
          leftMaster.T rightMaster.T)) = GComplex.Hom.id _ ∧
      (internalMapHom (boxtimesTwistIsoInv leftMaster.P rightMaster.P
          leftMaster.T rightMaster.T)).comp
        (internalMapHom (boxtimesTwistIso leftMaster.P rightMaster.P
          leftMaster.T rightMaster.T)) = GComplex.Hom.id _)

/-- Canonical construction of `StrictBarTraceNormalizationMaster` from `(P, T₁)` and `(Q, T₂)`. -/
def StrictBarTraceNormalizationMaster.mkOfPair (P : Bimodule C C) (Q : Bimodule D D)
    (T₁ : DGFunctor C C) (T₂ : DGFunctor D D) :
    StrictBarTraceNormalizationMaster C D where
  leftMaster := StrictBarTraceBimoduleMaster.mkOfTwist P T₁
  rightMaster := StrictBarTraceBimoduleMaster.mkOfTwist Q T₂
  shufflePackage := TraceNormalizationShufflePackage.mkOfPair P Q
  twistProductTraceIso := boxtimesTwist_trace_iso P Q T₁ T₂

/-- Top-level master synthesis theorem certifying simultaneous coherence across all fifteen strict
bimodule-bar, bar-unit, cone, cyclic trace-grading, normalization, and internal cyclic-shuffle
leaves. -/
theorem master_strict_bar_trace_normalization_assembly
    (P : Bimodule C C) (Q : Bimodule D D) (T₁ : DGFunctor C C) (T₂ : DGFunctor D D) :
    let M := StrictBarTraceNormalizationMaster.mkOfPair P Q T₁ T₂
    (∀ c e ξ,
      ((((rightUnitHom P).tensor (Hom.id P)).comp
          (associatorInvHom P (diagonal C) P)).app c e).mapH ξ =
        (((Hom.id P).tensor (leftUnitHom P)).app c e).mapH ξ) ∧
    (∀ a, (internalProjectZeroHom P a).comp (internalInsertZeroHom P a) =
      GComplex.Hom.id (P.obj a a)) ∧
    ((normalizeInternalHom P).comp (rawInternalMapHom (leftUnitHom P)) =
      (internalMapHom (leftUnitHom P)).comp (normalizeInternalHom ((diagonal C).tensor P))) ∧
    ((normalizeInternalHom Q).comp (rawInternalMapHom (rightUnitHom Q)) =
      (internalMapHom (rightUnitHom Q)).comp (normalizeInternalHom (Q.tensor (diagonal D)))) ∧
    (∀ n a x,
      rawBoundaryToNormalized P
        (GComplex.sumIncl (rawLayerComplex P) (n + 1) (rawGen P n a a (C.id a) x)) = 0) ∧
    (∀ a b x y,
      M.shufflePackage.normalizedShuffle.f
          ((rawInsertZeroHom P a).f x ⊗ₜ[k] (rawInsertZeroHom Q b).f y) =
        (internalInsertZeroHom (P.boxtimes Q) (a, b)).f (x ⊗ₜ[k] y)) ∧
    ((rawComplexMapHom (leftUnitHom (diagonal C)) =
        rawComplexMapHom (rightUnitHom (diagonal C))) ∧
      (internalMapHom (leftUnitHom (diagonal C)) =
        internalMapHom (rightUnitHom (diagonal C)))) :=
  ⟨associatorInvHom_triangle_mapH P P,
   projectZeroHom_comp_insertZeroHom P,
   (leftUnit_trace_normalize_comm P).1,
   (rightUnit_trace_normalize_comm Q).1,
   rawBoundaryToNormalized_leading_id P,
   normalizedShuffleFromRaw_zero_zero P Q,
   diagonal_unit_trace_eq C⟩

end MasterAssembly

end ExoticS4.Lib.Strict.StrictBarTraceNormalizationAssembly
