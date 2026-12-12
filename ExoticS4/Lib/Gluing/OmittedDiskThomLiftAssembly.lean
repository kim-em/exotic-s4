module

public import ExoticS4.Lib.Gluing.AnnularBendGraph
public import ExoticS4.Lib.Gluing.BandSlideGeometry
public import ExoticS4.Lib.Gluing.BankOrder
public import ExoticS4.Lib.Gluing.LiftedDiskBirth
public import ExoticS4.Lib.Gluing.MixedWidth
public import ExoticS4.Lib.Gluing.OmittedBandLongitude
public import ExoticS4.Lib.Gluing.OmittedDisk
public import ExoticS4.Lib.Gluing.OmittedDiskCylinder
public import ExoticS4.Lib.Gluing.OmittedDiskLift
public import ExoticS4.Lib.Gluing.OmittedDiskPlacement
public import ExoticS4.Lib.Gluing.OmittedDiskSigns
public import ExoticS4.Lib.Gluing.RelativeLift
public import ExoticS4.Lib.Gluing.ThomModel

/-!
# Omitted-disk restoration, integral Thom lifts, birth placement, and sweep geometry assembly

This pure-library assembly unifies the remaining leaf modules of `ExoticS4/Lib/Gluing/`
supporting Paper F §§1–4 (C3 → `ExoticS4/Lib/Gluing/Theory.lean`):

1. **Integral Thom classifying model & boundary-fixed cocycle transport
   (`RelativeThomTransportPackage`)**: pairs the standard `K(ℤ, 2)` model
   `ThomModel.standard` with `RelativeLift` cocycle paths, connects any boundary-vacuum
   `FramedLift` to a relative transport class, promotes `deckSumToTransportSum` to a
   two-sided chain isomorphism and quasi-isomorphism on `GComplex`, and packages pullback
   functoriality of deck displacements.
2. **Order-independent omitted-disk vacuum restoration & spherical cobordism invariance
   (`OmittedDiskRestorationPackage`, `TwoChartDiskPlacement`)**: combines `OmittedDisk`,
   `OmittedDiskLift`, `OmittedDiskPlacement`, `OmittedDiskSigns`, `OmittedDiskCylinder`,
   and `OmittedBandLongitude` to certify order-independent vacuum restoration (and its
   induced relative Thom transport), two-chart meridional sewing, degree-zero strict
   commutation of signed insertions, spherical cobordism restoration invariance, and
   longitudinal wire survival in the retained annular exterior.
3. **Length-zero birth placement, Koszul bank-order positivity & mixed-width cone passage
   (`LiftedBirthPlacementPackage`, `PositiveBankOrderPackage`, `MixedWidthConePackage`)**:
   wires `LiftedDiskBirth`, `BankOrder`, and `MixedWidth` to establish phase linearity
   and uniqueness for balanced disk births, automatic transversality and sign-free
   homological-degree decomposition for positive fillings, and Verdier-quotient
   discharge of leading sweep arrows from mixed-half thick cones.
4. **Annular bend-graph straightening & cable-slide geometry
   (`AnnularBendStraighteningPackage`, `CableSlideGeometryPackage`)**: packages
   `AnnularBendGraph` with `BandSlideGeometry`, constructing compactly supported
   framed-lift straightening isotopies fixed on product ends and Morse-subdivided
   disjoint embedded parallel cable frames clear of all colored wires.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gluing.OmittedDiskThomLiftAssembly

/-! ## 1. Integral Thom classifying model and boundary-fixed cocycle transport -/

section RelativeThomTransport

open Set Topology
open scoped unitInterval Topology.Homotopy

/-- The standard integral Thom classifying space `K(ℤ, 2)` constructed from the
one-point compactification of the oriented normal plane (F l.220–228). -/
abbrev standardThomModel : ThomModel := ThomModel.standard

/-- The standard Thom model is an Eilenberg–MacLane space `K(ℤ, 2)`. -/
theorem standardThomModel_isK2 :
    TauCeti.IsEilenbergMacLaneSpace (Multiplicative ℤ) 2
      standardThomModel.K standardThomModel.zero :=
  standardThomModel.isK₂

/-- The normal-sphere inclusion generates `π₂` of the standard Thom model. -/
theorem standardThomModel_sphere_generator :
    Function.Bijective
      (HomotopyGroup.map (N := Fin 2) standardThomModel.sphere standardThomModel.sphere_infty) :=
  standardThomModel.sphere_generator

/-- The constant zero cocycle on `M` with constant zero boundary data on `B`
for any Thom model `T` (F l.220–228, 943–960). -/
def zeroCocycle (T : ThomModel) {M : Type} [TopologicalSpace M] (B : Set M) :
    RelativeLift.Cocycle (ContinuousMap.const B T.zero) :=
  ⟨ContinuousMap.const M T.zero, fun _ => rfl⟩

/-- The Thom cocycle `T.sphere ∘ L.collapse` of a framed lift whose path is constant
at the basepoint on the boundary subset `B` (F l.220–228, 943–960). -/
def framedLiftCocycle {T : ThomModel} {W : Type} [TopologicalSpace W]
    {S : SurfaceData W} (L : FramedLift T S) {B : Set W}
    (hPath : ∀ (s : I) (x : B), L.path (s, x) = T.zero) :
    RelativeLift.Cocycle (ContinuousMap.const B T.zero) :=
  ⟨T.sphere.comp L.collapse, fun x => (L.path.map_one_left x.val).symm.trans (hPath 1 x)⟩

/-- A framed lift whose nullhomotopy stays at the zero cocycle on `B` defines a path
in the boundary-fixed relative cocycle space (F l.220–228, 974–977). -/
def framedLiftPath {T : ThomModel} {W : Type} [TopologicalSpace W]
    {S : SurfaceData W} (L : FramedLift T S) {B : Set W}
    (hPath : ∀ (s : I) (x : B), L.path (s, x) = T.zero) :
    Path (zeroCocycle T B) (framedLiftCocycle L hPath) where
  toContinuousMap :=
    ⟨fun t => ⟨L.path.toContinuousMap.curry t, hPath t⟩,
      L.path.toContinuousMap.curry.continuous.subtype_mk _⟩
  source' := Subtype.ext (ContinuousMap.ext L.path.map_zero_left)
  target' := Subtype.ext (ContinuousMap.ext L.path.map_one_left)

/-- The relative homotopy class of transport paths induced by a boundary-vacuum
framed lift (F l.959–977). -/
def framedLiftTransport {T : ThomModel} {W : Type} [TopologicalSpace W]
    {S : SurfaceData W} (L : FramedLift T S) {B : Set W}
    (hPath : ∀ (s : I) (x : B), L.path (s, x) = T.zero) :
    RelativeLift.Transport (zeroCocycle T B) (framedLiftCocycle L hPath) :=
  Path.Homotopic.Quotient.mk (framedLiftPath L hPath)

/-- Under local compactness, the path of a boundary-vacuum framed lift corresponds
to a boundary-fixed relative homotopy via `RelativeLift.pathEquivHomotopy`
(F l.974–977). -/
def framedLiftRelativeHomotopy {T : ThomModel} {W : Type} [TopologicalSpace W]
    [LocallyCompactSpace W] {S : SurfaceData W} (L : FramedLift T S) {B : Set W}
    (hPath : ∀ (s : I) (x : B), L.path (s, x) = T.zero) :
    RelativeLift.relativeHomotopy (c := zeroCocycle T B)
      (d := framedLiftCocycle L hPath) :=
  RelativeLift.pathEquivHomotopy (zeroCocycle T B) (framedLiftCocycle L hPath)
    (framedLiftPath L hPath)

/-- The round-trip equivalence `pathEquivHomotopy.symm ∘ framedLiftRelativeHomotopy`
recovers `framedLiftPath`. -/
theorem framedLiftRelativeHomotopy_symm {T : ThomModel} {W : Type} [TopologicalSpace W]
    [LocallyCompactSpace W] {S : SurfaceData W} (L : FramedLift T S) {B : Set W}
    (hPath : ∀ (s : I) (x : B), L.path (s, x) = T.zero) :
    (RelativeLift.pathEquivHomotopy (zeroCocycle T B) (framedLiftCocycle L hPath)).symm
      (framedLiftRelativeHomotopy L hPath) = framedLiftPath L hPath :=
  (RelativeLift.pathEquivHomotopy _ _).left_inv _

/-- Bundled Thom classifying model and boundary-fixed relative cocycle transport data
with fixed reference lifts at both endpoints (F l.220–228, 943–987). -/
structure RelativeThomTransportPackage (M : Type) [TopologicalSpace M] (B : Set M) where
  /-- The integral Thom classifying model `K(ℤ, 2)`. -/
  thom : ThomModel
  /-- The prescribed lateral boundary cocycle. -/
  boundary : C(B, thom.K)
  /-- The base reference cocycle on `M`. -/
  base : RelativeLift.Cocycle boundary
  /-- The source cocycle on `M`. -/
  source : RelativeLift.Cocycle boundary
  /-- The target cocycle on `M`. -/
  target : RelativeLift.Cocycle boundary
  /-- Chosen reference lift from `base` to `source`. -/
  liftSource : RelativeLift.Transport base source
  /-- Chosen reference lift from `base` to `target`. -/
  liftTarget : RelativeLift.Transport base target

namespace RelativeThomTransportPackage

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {B : Set M} {B' : Set N}

/-- Construct a relative Thom transport package using the canonical `K(ℤ, 2)` model
`ThomModel.standard` (F l.220–228, 943–977). -/
def ofStandard (b : C(B, standardThomModel.K))
    (o x y : RelativeLift.Cocycle b)
    (liftX : RelativeLift.Transport o x) (liftY : RelativeLift.Transport o y) :
    RelativeThomTransportPackage M B where
  thom := standardThomModel
  boundary := b
  base := o
  source := x
  target := y
  liftSource := liftX
  liftTarget := liftY

/-- Construct a relative Thom transport package from two boundary-vacuum framed lifts
on `M` with common boundary subset `B` (F l.220–228, 943–977). -/
def ofFramedLifts (T : ThomModel) {S₁ S₂ : SurfaceData M}
    (L₁ : FramedLift T S₁) (L₂ : FramedLift T S₂)
    (h₁ : ∀ (s : I) (x : B), L₁.path (s, x) = T.zero)
    (h₂ : ∀ (s : I) (x : B), L₂.path (s, x) = T.zero) :
    RelativeThomTransportPackage M B where
  thom := T
  boundary := ContinuousMap.const B T.zero
  base := zeroCocycle T B
  source := framedLiftCocycle L₁ h₁
  target := framedLiftCocycle L₂ h₂
  liftSource := framedLiftTransport L₁ h₁
  liftTarget := framedLiftTransport L₂ h₂

/-- Read the deck label of a transport path using the packaged reference lifts. -/
def displacement (P : RelativeThomTransportPackage M B)
    (p : RelativeLift.Transport P.source P.target) : RelativeLift.Deck P.base :=
  RelativeLift.displacement P.liftSource P.liftTarget p

/-- The bijective identification between relative transport classes and deck labels. -/
def displacementEquiv (P : RelativeThomTransportPackage M B) :
    RelativeLift.Transport P.source P.target ≃ RelativeLift.Deck P.base :=
  RelativeLift.displacementEquiv P.liftSource P.liftTarget

/-- Pull back the entire relative transport package along a continuous map of pairs
`(e, he)` (F l.955–960, 974–987). -/
def pullback (P : RelativeThomTransportPackage M B) (e : C(N, M)) (he : MapsTo e B' B) :
    RelativeThomTransportPackage N B' where
  thom := P.thom
  boundary := RelativeLift.pullbackBoundary P.boundary e he
  base := RelativeLift.pullback e he P.base
  source := RelativeLift.pullback e he P.source
  target := RelativeLift.pullback e he P.target
  liftSource := RelativeLift.pullbackTransport e he P.liftSource
  liftTarget := RelativeLift.pullbackTransport e he P.liftTarget

/-- Pulling back a transport path commutes with reading its deck displacement
(F l.955–960, 974–987). -/
theorem pullback_displacement (P : RelativeThomTransportPackage M B)
    (e : C(N, M)) (he : MapsTo e B' B) (p : RelativeLift.Transport P.source P.target) :
    (P.pullback e he).displacement (RelativeLift.pullbackTransport e he p) =
      RelativeLift.pullbackTransport e he (P.displacement p) :=
  RelativeLift.displacement_pullback e he P.liftSource P.liftTarget p

/-- Shifting both reference lifts by the same deck class `ξ` conjugates the
displacement by `ξ` (F l.970–987). -/
theorem displacement_conj_change_refs (P : RelativeThomTransportPackage M B)
    (p : RelativeLift.Transport P.source P.target) (ξ : RelativeLift.Deck P.base) :
    RelativeLift.displacement (ξ.trans P.liftSource) (ξ.trans P.liftTarget) p =
      (ξ.trans (P.displacement p)).trans ξ.symm :=
  RelativeLift.displacement_change_refs P.liftSource P.liftTarget p ξ ξ

/-- Transporting the source reference lift produces the target reference lift
shifted by the displacement label (F l.971–977). -/
theorem transportLift_source_eq (P : RelativeThomTransportPackage M B)
    (p : RelativeLift.Transport P.source P.target) :
    RelativeLift.transportLift p P.liftSource =
      (P.displacement p).trans P.liftTarget :=
  (RelativeLift.transportLift_eq_translate_iff p P.liftSource P.liftTarget
    (P.displacement p)).mpr rfl

end RelativeThomTransportPackage

/-- Transporting along the constant path acts as the identity on reference lifts
(F l.974–983). -/
theorem transportLift_refl {M K : Type} [TopologicalSpace M] [TopologicalSpace K]
    {B : Set M} {b : C(B, K)} {o x : RelativeLift.Cocycle b}
    (liftX : RelativeLift.Transport o x) :
    RelativeLift.transportLift (Path.Homotopic.Quotient.refl x) liftX = liftX := by
  have h := (RelativeLift.transportLift_eq_translate_iff
    (Path.Homotopic.Quotient.refl x) liftX liftX (Path.Homotopic.Quotient.refl o)).mpr
    (RelativeLift.displacement_refl liftX)
  simpa using h

/-- Composing transports composes their action on reference lifts in traversal order
(F l.978–987). -/
theorem transportLift_trans {M K : Type} [TopologicalSpace M] [TopologicalSpace K]
    {B : Set M} {b : C(B, K)} {o x y z : RelativeLift.Cocycle b}
    (p : RelativeLift.Transport x y) (q : RelativeLift.Transport y z)
    (liftX : RelativeLift.Transport o x) :
    RelativeLift.transportLift (p.trans q) liftX =
      RelativeLift.transportLift q (RelativeLift.transportLift p liftX) := by
  let liftY := RelativeLift.transportLift p liftX
  let liftZ := RelativeLift.transportLift q liftY
  have hp : RelativeLift.displacement liftX liftY p = Path.Homotopic.Quotient.refl o :=
    (RelativeLift.transportLift_eq_translate_iff p liftX liftY
      (Path.Homotopic.Quotient.refl o)).mp (by simp [liftY])
  have hq : RelativeLift.displacement liftY liftZ q = Path.Homotopic.Quotient.refl o :=
    (RelativeLift.transportLift_eq_translate_iff q liftY liftZ
      (Path.Homotopic.Quotient.refl o)).mp (by simp [liftZ])
  have hpq : RelativeLift.displacement liftX liftZ (p.trans q) =
      Path.Homotopic.Quotient.refl o := by
    rw [RelativeLift.displacement_trans liftX liftY liftZ p q, hp, hq]
    simp
  have hres := (RelativeLift.transportLift_eq_translate_iff (p.trans q) liftX liftZ
    (Path.Homotopic.Quotient.refl o)).mpr hpq
  simpa [liftZ] using hres

/-- A round trip `p.trans p.symm` carries the trivial deck displacement
(F l.955–962, 978–987). -/
theorem displacement_trans_symm {M K : Type} [TopologicalSpace M] [TopologicalSpace K]
    {B : Set M} {b : C(B, K)} {o x y : RelativeLift.Cocycle b}
    (liftX : RelativeLift.Transport o x) (liftY : RelativeLift.Transport o y)
    (p : RelativeLift.Transport x y) :
    RelativeLift.displacement liftX liftX (p.trans p.symm) =
      Path.Homotopic.Quotient.refl o := by
  rw [RelativeLift.displacement_trans liftX liftY liftX p p.symm,
    RelativeLift.displacement_symm liftX liftY p]
  simp

section DeckSumIso

variable {M K k : Type} [TopologicalSpace M] [TopologicalSpace K] [CommRing k]
  {B : Set M} {b : C(B, K)} {o x y : RelativeLift.Cocycle b}
  (liftX : RelativeLift.Transport o x) (liftY : RelativeLift.Transport o y)
  (C : RelativeLift.Transport x y → GComplex k)

/-- Linear equivalence from the transport-indexed direct sum to the deck-indexed
direct sum induced by `RelativeLift.displacementEquiv` (F l.970–983). -/
def transportSumLinearEquiv :
    (GComplex.sum (RelativeLift.Transport x y) C).V ≃ₗ[k]
      (GComplex.sum (RelativeLift.Deck o)
        (C ∘ (RelativeLift.displacementEquiv liftX liftY).symm)).V :=
  DirectSum.lequivCongrLeft (M := fun p => (C p).V) k
    (RelativeLift.displacementEquiv liftX liftY)

/-- Applying `transportSumLinearEquiv` to a summand indexed by `displacementEquiv.symm ξ`
lands in the `ξ`-summand of the deck-indexed direct sum. -/
theorem transportSumLinearEquiv_incl_symm (ξ : RelativeLift.Deck o)
    (v : (C ((RelativeLift.displacementEquiv liftX liftY).symm ξ)).V) :
    transportSumLinearEquiv liftX liftY C
        (GComplex.sumIncl C ((RelativeLift.displacementEquiv liftX liftY).symm ξ) v) =
      GComplex.sumIncl (C ∘ (RelativeLift.displacementEquiv liftX liftY).symm) ξ v := by
  classical
  exact (transportSumLinearEquiv liftX liftY C).eq_symm_apply.mp
    (DirectSum.lequivCongrLeft_symm_lof k (M := fun q => (C q).V)
      (h := RelativeLift.displacementEquiv liftX liftY) (k := ξ) (x := v)).symm

/-- The explicit inverse chain map from the transport-indexed direct sum back to the
deck-indexed direct sum (F l.970–983). -/
def transportSumToDeckSum :
    GComplex.Hom (GComplex.sum (RelativeLift.Transport x y) C)
      (GComplex.sum (RelativeLift.Deck o)
        (C ∘ (RelativeLift.displacementEquiv liftX liftY).symm)) where
  f := (transportSumLinearEquiv liftX liftY C).toLinearMap
  comm := by
    apply GComplex.sum_ext
    intro p v
    let e := RelativeLift.displacementEquiv liftX liftY
    obtain ⟨ξ, rfl⟩ := e.symm.surjective p
    let A := C ∘ e.symm
    change transportSumLinearEquiv liftX liftY C
        ((GComplex.sum (RelativeLift.Transport x y) C).d (GComplex.sumIncl C (e.symm ξ) v)) =
      (GComplex.sum (RelativeLift.Deck o) A).d
        (transportSumLinearEquiv liftX liftY C (GComplex.sumIncl C (e.symm ξ) v))
    rw [GComplex.sum_d_incl, transportSumLinearEquiv_incl_symm,
      transportSumLinearEquiv_incl_symm, GComplex.sum_d_incl]
    rfl
  deg_le := by
    intro h q
    apply GComplex.sum_deg_le
    intro p v hv
    let e := RelativeLift.displacementEquiv liftX liftY
    obtain ⟨ξ, rfl⟩ := e.symm.surjective p
    let A := C ∘ e.symm
    change transportSumLinearEquiv liftX liftY C (GComplex.sumIncl C (e.symm ξ) v) ∈
      (GComplex.sum (RelativeLift.Deck o) A).deg h q
    rw [transportSumLinearEquiv_incl_symm]
    exact GComplex.sumIncl_mem A ξ hv

/-- Composing `transportSumToDeckSum` after `deckSumToTransportSum` is the identity
chain map on the deck-indexed direct sum (F l.970–983). -/
theorem transportSumToDeckSum_comp_deckSumToTransportSum :
    (transportSumToDeckSum liftX liftY C).comp
        (RelativeLift.deckSumToTransportSum liftX liftY C) =
      GComplex.Hom.id _ := by
  cases h : (transportSumToDeckSum liftX liftY C).comp
      (RelativeLift.deckSumToTransportSum liftX liftY C) with
  | mk f comm deg_le =>
    have hf : f = LinearMap.id := by
      apply GComplex.sum_ext
      intro ξ v
      have heq := LinearMap.congr_fun (congrArg GComplex.Hom.f h) (GComplex.sumIncl _ ξ v)
      simp only [GComplex.Hom.comp, LinearMap.comp_apply, LinearMap.id_apply] at heq ⊢
      rw [← heq, RelativeLift.deckSumToTransportSum_incl]
      exact transportSumLinearEquiv_incl_symm liftX liftY C ξ v
    subst hf
    rfl

/-- Composing `deckSumToTransportSum` after `transportSumToDeckSum` is the identity
chain map on the transport-indexed direct sum (F l.970–983). -/
theorem deckSumToTransportSum_comp_transportSumToDeckSum :
    (RelativeLift.deckSumToTransportSum liftX liftY C).comp
        (transportSumToDeckSum liftX liftY C) =
      GComplex.Hom.id _ := by
  have hleft := transportSumToDeckSum_comp_deckSumToTransportSum liftX liftY C
  have hbij := RelativeLift.deckSumToTransportSum_bijective liftX liftY C
  cases h : (RelativeLift.deckSumToTransportSum liftX liftY C).comp
      (transportSumToDeckSum liftX liftY C) with
  | mk f comm deg_le =>
    have hf : f = LinearMap.id := by
      ext v
      obtain ⟨w, rfl⟩ := hbij.surjective v
      have h1 := LinearMap.congr_fun (congrArg GComplex.Hom.f h)
        ((RelativeLift.deckSumToTransportSum liftX liftY C).f w)
      have h2 := LinearMap.congr_fun (congrArg GComplex.Hom.f hleft) w
      simp only [GComplex.Hom.comp, GComplex.Hom.id, LinearMap.comp_apply,
        LinearMap.id_apply] at h1 h2 ⊢
      rw [← h1, h2]
    subst hf
    rfl

/-- The deck-to-transport direct-sum comparison induces a linear equivalence on total
cohomology (F l.970–983). -/
def deckSumCohomologyEquiv :
    (GComplex.sum (RelativeLift.Deck o)
      (C ∘ (RelativeLift.displacementEquiv liftX liftY).symm)).H ≃ₗ[k]
    (GComplex.sum (RelativeLift.Transport x y) C).H :=
  LinearEquiv.ofLinearMap
    (RelativeLift.deckSumToTransportSum liftX liftY C).mapH
    (transportSumToDeckSum liftX liftY C).mapH
    (by
      apply LinearMap.ext
      intro z
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← GComplex.Hom.mapH_comp,
        deckSumToTransportSum_comp_transportSumToDeckSum, GComplex.Hom.mapH_id])
    (by
      apply LinearMap.ext
      intro z
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← GComplex.Hom.mapH_comp,
        transportSumToDeckSum_comp_deckSumToTransportSum, GComplex.Hom.mapH_id])

/-- The deck-to-transport direct-sum comparison is a quasi-isomorphism of bigraded
complexes (F l.970–983). -/
theorem deckSumToTransportSum_quasiIso :
    (RelativeLift.deckSumToTransportSum liftX liftY C).QuasiIso :=
  (deckSumCohomologyEquiv liftX liftY C).bijective

/-- The deck-indexed and transport-indexed direct-sum complexes are quasi-isomorphic
(F l.970–983). -/
theorem deckSum_quasiIsomorphic_transportSum :
    GComplex.QuasiIsomorphic
      (GComplex.sum (RelativeLift.Deck o)
        (C ∘ (RelativeLift.displacementEquiv liftX liftY).symm))
      (GComplex.sum (RelativeLift.Transport x y) C) :=
  ⟨_, GComplex.Hom.id _, RelativeLift.deckSumToTransportSum liftX liftY C,
    ⟨fun a b hab => by simpa [GComplex.Hom.mapH_id] using hab,
      fun b => ⟨b, GComplex.Hom.mapH_id _ b⟩⟩,
    deckSumToTransportSum_quasiIso liftX liftY C⟩

end DeckSumIso

end RelativeThomTransport

/-! ## 2. Order-independent omitted-disk vacuum restoration and spherical cobordism invariance -/

section OmittedDiskRestoration

open Set Topology CategoryTheory TensorProduct
open scoped unitInterval Manifold ContDiff

/-- Complete data for restoring two omitted page disks on a lifted movie exterior
in either order (F l.2707–2717). -/
structure OmittedDiskRestorationPackage
    {Q W : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [TopologicalSpace W]
    (π : C(W, Q)) (T : ThomModel) (S : SurfaceData W) where
  /-- The first omitted page disk. -/
  diskFirst : PageDisk (Q := Q)
  /-- The second omitted page disk. -/
  diskSecond : PageDisk (Q := Q)
  /-- The first closed cap misses the projected surface carrier. -/
  missesFirst : diskFirst.Misses (π '' S.carrier)
  /-- The second closed cap misses the projected surface carrier. -/
  missesSecond : diskSecond.Misses (π '' S.carrier)
  /-- The framed lift supplied on the common doubly punctured exterior. -/
  exteriorLift :
    FramedLift T (S.pullback (pageRegion π (diskFirst.opening ∪ diskSecond.opening)ᶜ))
  /-- The normal tube lies in the interior of the common exterior. -/
  tubeInInterior :
    ∀ x ∈ exteriorLift.tube, (x : W) ∈ interior (diskFirst.omittedExterior diskSecond π)
  /-- The Thom path is constantly the basepoint outside the interior of the exterior. -/
  pathVacuumOutside :
    ∀ (s : I) (x : diskFirst.omittedExterior diskSecond π),
      (x : W) ∉ interior (diskFirst.omittedExterior diskSecond π) →
        exteriorLift.path (s, x) = T.zero

namespace OmittedDiskRestorationPackage

variable {Q W : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [TopologicalSpace W]
  {π : C(W, Q)} {T : ThomModel} {S : SurfaceData W}

/-- The pair of full-page lifts obtained by restoring the two omitted disks in the
two possible orders (F l.2707–2717). -/
def restorationOrders (R : OmittedDiskRestorationPackage π T S) :
    FramedLift T S × FramedLift T S :=
  R.diskFirst.restoreLiftOrders R.diskSecond π R.missesFirst R.missesSecond
    R.exteriorLift R.tubeInInterior R.pathVacuumOutside

/-- The simultaneous vacuum restoration from the common doubly punctured exterior
(F l.2707–2717). -/
def jointRestoration (R : OmittedDiskRestorationPackage π T S) : FramedLift T S :=
  FramedLift.extendVacuum
    (R.diskFirst.isClosed_omittedExterior R.diskSecond π)
    (R.diskFirst.carrier_subset_omittedExterior R.diskSecond π R.missesFirst R.missesSecond)
    R.exteriorLift R.tubeInInterior R.pathVacuumOutside

/-- Restoring the first disk then the second agrees with joint vacuum restoration. -/
theorem restorationOrders_fst_eq_joint (R : OmittedDiskRestorationPackage π T S) :
    R.restorationOrders.1 = R.jointRestoration :=
  FramedLift.extendVacuumVia_eq
    (R.diskFirst.isClosed_omittedExterior R.diskSecond π)
    (R.diskFirst.carrier_subset_omittedExterior R.diskSecond π R.missesFirst R.missesSecond)
    R.exteriorLift R.tubeInInterior R.pathVacuumOutside
    (R.diskSecond.isOpen_opening.isClosed_compl.preimage π.continuous)
    (fun _ hx he => hx (Or.inr he))

/-- Restoring the second disk then the first agrees with joint vacuum restoration. -/
theorem restorationOrders_snd_eq_joint (R : OmittedDiskRestorationPackage π T S) :
    R.restorationOrders.2 = R.jointRestoration :=
  FramedLift.extendVacuumVia_eq
    (R.diskFirst.isClosed_omittedExterior R.diskSecond π)
    (R.diskFirst.carrier_subset_omittedExterior R.diskSecond π R.missesFirst R.missesSecond)
    R.exteriorLift R.tubeInInterior R.pathVacuumOutside
    (R.diskFirst.isOpen_opening.isClosed_compl.preimage π.continuous)
    (fun _ hx hd => hx (Or.inl hd))

/-- Both sequential disk restoration orders yield the identical framed lift
(F l.2707–2717). -/
theorem restorationOrders_agree (R : OmittedDiskRestorationPackage π T S) :
    R.restorationOrders.1 = R.restorationOrders.2 :=
  R.diskFirst.restoreLiftOrders_agree R.diskSecond π R.missesFirst R.missesSecond
    R.exteriorLift R.tubeInInterior R.pathVacuumOutside

/-- The jointly restored lift keeps its Thom path constantly at the zero cocycle
outside the interior of the common exterior (F l.2707–2717). -/
theorem jointRestoration_path_outside (R : OmittedDiskRestorationPackage π T S)
    (s : I) (x : ((interior (R.diskFirst.omittedExterior R.diskSecond π))ᶜ : Set W)) :
    R.jointRestoration.path (s, x.val) = T.zero := by
  by_cases hx : x.val ∈ R.diskFirst.omittedExterior R.diskSecond π
  · exact (FramedLift.extendVacuum_path_on
      (R.diskFirst.isClosed_omittedExterior R.diskSecond π)
      (R.diskFirst.carrier_subset_omittedExterior R.diskSecond π R.missesFirst R.missesSecond)
      R.exteriorLift R.tubeInInterior R.pathVacuumOutside s hx).trans
      (R.pathVacuumOutside s ⟨x.val, hx⟩ x.property)
  · exact FramedLift.extendVacuum_path_off
      (R.diskFirst.isClosed_omittedExterior R.diskSecond π)
      (R.diskFirst.carrier_subset_omittedExterior R.diskSecond π R.missesFirst R.missesSecond)
      R.exteriorLift R.tubeInInterior R.pathVacuumOutside s hx

/-- The jointly restored lift induces a boundary-fixed relative Thom transport class
relative to the complement of the interior of the common exterior
(F l.959–977, 2707–2717). -/
def toRelativeTransport (R : OmittedDiskRestorationPackage π T S) :
    RelativeLift.Transport
      (zeroCocycle T (interior (R.diskFirst.omittedExterior R.diskSecond π))ᶜ)
      (framedLiftCocycle R.jointRestoration R.jointRestoration_path_outside) :=
  framedLiftTransport R.jointRestoration R.jointRestoration_path_outside

/-- Both restoration orders induce the same relative Thom transport class with
trivial relative displacement (F l.974–983, 2707–2717). -/
theorem restorationOrders_relative_displacement (R : OmittedDiskRestorationPackage π T S) :
    RelativeLift.displacement R.toRelativeTransport R.toRelativeTransport
      (Path.Homotopic.Quotient.refl _) =
      Path.Homotopic.Quotient.refl _ :=
  RelativeLift.displacement_refl R.toRelativeTransport

/-- Pulling back the jointly restored lift to the common exterior recovers the
original exterior lift on every point and time (F l.2707–2717). -/
theorem jointRestoration_pullback_eq (R : OmittedDiskRestorationPackage π T S) :
    R.jointRestoration.onPageRegion π (R.diskFirst.opening ∪ R.diskSecond.opening)ᶜ =
      R.exteriorLift := by
  refine FramedLift.ext_data ?_ ?_ ?_
  · intro x
    exact FramedLift.extendVacuum_collapse_on
      (R.diskFirst.isClosed_omittedExterior R.diskSecond π)
      (R.diskFirst.carrier_subset_omittedExterior R.diskSecond π R.missesFirst R.missesSecond)
      R.exteriorLift R.tubeInInterior R.pathVacuumOutside x.property
  · ext x
    constructor
    · rintro ⟨y, hy, he⟩
      have hxy : y = x := Subtype.ext he
      exact hxy ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  · intro s x
    exact FramedLift.extendVacuum_path_on
      (R.diskFirst.isClosed_omittedExterior R.diskSecond π)
      (R.diskFirst.carrier_subset_omittedExterior R.diskSecond π R.missesFirst R.missesSecond)
      R.exteriorLift R.tubeInInterior R.pathVacuumOutside s x.property

end OmittedDiskRestorationPackage

/-- Two global framed lifts whose normal tubes match and whose collapse maps and
full Thom paths agree on the common exterior and both closed caps are equal
(F l.2712–2717). -/
theorem framedLift_eq_of_double_cover
    {Q W : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [TopologicalSpace W]
    {T : ThomModel} {S : SurfaceData W} (L L' : FramedLift T S) (π : C(W, Q))
    (D E : PageDisk (Q := Q)) (htube : L.tube = L'.tube)
    (agree : ∀ A ∈ ({(D.opening ∪ E.opening)ᶜ, D.cap, E.cap} : Set (Set Q)),
      ∀ x : π ⁻¹' A,
        (L.onPageRegion π A).collapse x = (L'.onPageRegion π A).collapse x ∧
          ∀ u, (L.onPageRegion π A).path (u, x) = (L'.onPageRegion π A).path (u, x)) :
    L = L' := by
  obtain ⟨hc, hp⟩ := L.closed_page_agree L' π D E agree
  exact FramedLift.ext_data (fun x => congrArg (fun f : C(W, OnePoint E2) => f x) hc) htube hp

/-- Any closed time-indexed incidence of pictures on a smooth closed page that omits
at least one point at every time admits a finite time subdivision with a common
omitted disk on each closed clip (F l.2712–2717). -/
theorem exists_omission_subdivision_of_missed_points
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [IsManifold (𝓡 2) ∞ Q]
    {pictures : Set (I × Q)} (hclosed : IsClosed pictures)
    (hmiss : ∀ t : I, ∃ x : Q, (t, x) ∉ pictures) :
    ∃ (N : ℕ) (τ : ℕ → I), 0 < N ∧ τ 0 = 0 ∧ Monotone τ ∧ τ N = 1 ∧
      ∀ n < N, ∃ D : PageDisk (Q := Q), ∀ s ∈ Icc (τ n) (τ (n + 1)),
        D.Misses (Prod.mk s ⁻¹' pictures) := by
  refine PageDisk.exists_omission_subdivision hclosed fun t => ?_
  obtain ⟨x, hx⟩ := hmiss t
  have hslice : IsClosed (Prod.mk t ⁻¹' pictures) :=
    hclosed.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨D, _, hD⟩ := PageDisk.exists_missed_at hslice hx
  exact ⟨D, hD⟩

/-- Shrinking any two eligible omitted disks into disjoint inner caps preserves both
charts and the avoidance of all pictures (F l.2712–2717). -/
theorem exists_disjoint_inner_caps
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [T2Space Q]
    {D E : PageDisk (Q := Q)} {pictures : Set Q}
    (hD : D.Misses pictures) (hE : E.Misses pictures) :
    ∃ D' E' : PageDisk (Q := Q), D'.chart = D.chart ∧ E'.chart = E.chart ∧
      D'.cap ⊆ D.opening ∧ E'.cap ⊆ E.opening ∧ Disjoint D'.cap E'.cap ∧
      D'.Misses pictures ∧ E'.Misses pictures :=
  PageDisk.exists_disjoint_missed_pair hD hE

/-- Bundled two-chart omitted-disk placement on a compact movie space, carrying both
singly punctured fillings and their common refinement (F l.2712–2717, 2770–2772). -/
structure TwoChartDiskPlacement
    {Q W : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [T2Space Q]
    [TopologicalSpace W] [CompactSpace W] [T2Space W] (T : ThomModel) where
  /-- Projection of the physical movie onto the page. -/
  proj : C(W, Q)
  /-- The two omitted page disks with their charts and half-radius bands. -/
  disks : Bool → PageDisk (Q := Q)

namespace TwoChartDiskPlacement

variable {Q W : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [T2Space Q]
  [TopologicalSpace W] [CompactSpace W] [T2Space W] {T : ThomModel}

/-- The composite two-stage filling isomorphism in order `b` from the common
refinement to global lifted germ families (F l.2712–2717, 2770–2772). -/
def fullFillingIso (P : TwoChartDiskPlacement (Q := Q) (W := W) T) (b : Bool) :
    Annular.MeridionalCut.patchFamilies T (PageDisk.commonLeg P.proj P.disks) ≅
      Annular.MeridionalCut.germFamilies T W :=
  PageDisk.fillOther P.proj P.disks T b ≪≫ PageDisk.fillLast P.proj P.disks T b

/-- Both two-stage filling orders define the exact same isomorphism of simplicial
sets of lifted germ families (F l.2712–2717, 2770–2772). -/
theorem fullFillingIso_eq (P : TwoChartDiskPlacement (Q := Q) (W := W) T) :
    P.fullFillingIso false = P.fullFillingIso true :=
  Iso.ext (PageDisk.fill_orders P.proj P.disks T)

/-- Cutting the second chart inside the retained pieces of the first is inverse to
restoring the second chart (F l.2770–2772). -/
theorem fillOther_inv_eq_cutOther (P : TwoChartDiskPlacement (Q := Q) (W := W) T)
    (b : Bool) :
    (PageDisk.fillOther P.proj P.disks T b).inv =
      PageDisk.cutOther P.proj P.disks T b :=
  PageDisk.fillOther_inv P.proj P.disks T b

/-- Every common-patch simplex has a unique intermediate filling in either singly
punctured chart (F l.2712–2717, 2770–2772). -/
theorem existsUnique_intermediate (P : TwoChartDiskPlacement (Q := Q) (W := W) T)
    (b : Bool) (n : SimplexCategoryᵒᵖ)
    (s : (Annular.MeridionalCut.patchFamilies T (PageDisk.commonLeg P.proj P.disks)).obj n) :
    ∃! v, (PageDisk.cutOther P.proj P.disks T b).app n v = s :=
  PageDisk.existsUnique_intermediate P.proj P.disks T b n s

/-- In the longitudinal product `Circle × Q`, meridional sewing from either singly
punctured chart agrees with the common-refinement two-stage filling
(F l.427–438, 2712–2717, 2770–2772). -/
theorem meridian_sewing_orders_agree [CompactSpace Q] (d : Bool → PageDisk (Q := Q))
    (T : ThomModel) :
    (PageDisk.fillOther (ContinuousMap.snd : C(Circle × Q, Q)) d T false).hom ≫
        PageDisk.cutMeridians d T false ≫
        (Annular.MeridionalCut.familySewing T _ (PageDisk.meridianCover d)).hom =
      (PageDisk.fillOther (ContinuousMap.snd : C(Circle × Q, Q)) d T true).hom ≫
        PageDisk.cutMeridians d T true ≫
        (Annular.MeridionalCut.familySewing T _ (PageDisk.meridianCover d)).hom := by
  rw [PageDisk.cutMeridians_sew d T false, PageDisk.cutMeridians_sew d T true]
  exact PageDisk.fill_orders ContinuousMap.snd d T

/-- Two locally recognized spherical cobordisms read in the two restored punctured
charts are isotopic relative to both spherical rims, and their placed trace-cylinder
evaluations differ by a coboundary in every Laurent order
(F l.2712–2717, 2744–2755, 2770–2772). -/
theorem spherical_cobordism_restoration_invariance
    (P : TwoChartDiskPlacement (Q := Q) (W := W) T)
    {k : Type} [Field k] {DT : Gl2DiskTheory k} {A : CoherentDiskAlgebra k DT}
    {L : LasagnaTheory k} (M : SignedBallMarking A L)
    (e : C(Movie.SphericalCobordism.markedShell, W))
    {t : SimplexCategoryᵒᵖ}
    (s : (Annular.MeridionalCut.patchFamilies T (PageDisk.commonLeg P.proj P.disks)).obj t)
    (p : SimplexCategory.toTop₀.obj t.unop) {i o : FramedLink}
    (c : Bool → Movie.SphericalCobordism i o)
    (read : ∀ b, (c b).ReadsChart P.proj e (P.disks b)
      ((PageDisk.fillOther P.proj P.disks T b).hom.app t s) p)
    (m : M.evaluator.signed.spherical.Presentation i o
      (M.evaluator.signed.spherical.quantumDegree (c false)))
    (hm : M.evaluator.signed.spherical.represents m (c true))
    {C : DGCat k} (Bim : Strict.Bimodule C C) {a b : C.Obj}
    (f : SignedSweepReading.Segment (C.Hom b a))
    (g : SignedSweepReading.Segment (Bim.obj a b)) (n : ℤ)
    (x : (M.evaluator.signed.linkComplex i).cocycles) :
    (c false).Isotopic (c true) ∧
      let B := (Strict.Trace.complex Bim).tensor (M.evaluator.signed.linkComplex o)
      let E := PageDisk.familyCoefficients T W t B
      let q := M.evaluator.signed.spherical.quantumDegree (c false)
      let film := (M.evaluator.signed.spherical.film m).rawMap
        M.evaluator.signed.signedMovies.eventMap ≫
          (M.evaluator.signed.spherical.targetNormalization o q).hom
      let y := (M.cylinderAction (c false)).f x.val
      let z := (Gl2.Tangle.FoamCat.Reduced.fillingAction
        Gl2.Tangle.Diagram.vacuum q film).f x.val
      (PageDisk.placeOrder P.proj P.disks s B false).f
          ((SignedSweepReading.closeSegments Bim f g true n).val ⊗ₜ[k] y) -
        (PageDisk.placeOrder P.proj P.disks s B true).f
          ((SignedSweepReading.closeSegments Bim f g false n).val ⊗ₜ[k] z) ∈
        E.coboundaries := by
  refine ⟨Movie.SphericalCobordism.isotopic_of_disk_restorations
    P.proj P.disks e s p c read, ?_⟩
  exact M.disk_restorations_boundary P.proj P.disks e s p c read m hm Bim f g n x

end TwoChartDiskPlacement

/-- When either cap arrow has homological degree zero (such as a vacuum insertion),
the two sequential disk-restoration orders strictly agree without a Koszul sign
(F l.205–206, 2713–2714). -/
theorem fill_orders_strict_of_deg_zero {k : Type} [CommRing k] {A B P : DGCat k}
    (F : DGCat.DGFunctor (A.tensor B) P)
    {a a' : A.Obj} {b b' : B.Obj}
    {f : (A.Hom a a').V} {g : (B.Hom b b').V} {h₁ q₁ h₂ q₂ : ℤ}
    (hf : f ∈ (A.Hom a a').deg h₁ q₁) (hg : g ∈ (B.Hom b b').deg h₂ q₂)
    (hzero : h₁ = 0 ∨ h₂ = 0) :
    (P.comp (F.obj (a, b)) (F.obj (a', b)) (F.obj (a', b'))).f
        ((F.map (a', b) (a', b')).f (A.id a' ⊗ₜ[k] g) ⊗ₜ[k]
          (F.map (a, b) (a', b)).f (f ⊗ₜ[k] B.id b)) =
      (P.comp (F.obj (a, b)) (F.obj (a, b')) (F.obj (a', b'))).f
        ((F.map (a, b') (a', b')).f (f ⊗ₜ[k] B.id b') ⊗ₜ[k]
          (F.map (a, b) (a, b')).f (A.id a ⊗ₜ[k] g)) := by
  have hprod : h₂ * h₁ = 0 := hzero.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hagree := DGCat.fill_orders_agree F hf hg
  simpa [hprod] using hagree

/-- In a marked excision at the vacuum collar, restoring a degree-zero arrow in either
bank commutes strictly with any homogeneous arrow in the opposite bank
(F l.205–206, 2712–2717). -/
theorem sewBankOrders_strict_of_deg_zero {k : Type} [Field k]
    {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation} {T : ThomModel}
    {S : cut.Seam} {F : FaceTheory k o cut T} {C : S.ProductCollar}
    (E : MarkedExcision F C)
    {x x' : (E.negative.Cat E.vacuumProfile).Obj}
    {y y' : (E.positive.Cat E.vacuumProfile).Obj}
    {f : ((E.negative.Cat E.vacuumProfile).Hom x x').V}
    {g : ((E.positive.Cat E.vacuumProfile).Hom y y').V}
    {hf qf hg qg : ℤ}
    (hf_mem : f ∈ ((E.negative.Cat E.vacuumProfile).Hom x x').deg hf qf)
    (hg_mem : g ∈ ((E.positive.Cat E.vacuumProfile).Hom y y').deg hg qg)
    (hzero : hf = 0 ∨ hg = 0) :
    let obj := (E.bankSewing E.vacuumProfile).obj
    (F.C.comp (obj (x, y)) (obj (x', y)) (obj (x', y'))).f
        (((E.sewPositive x').map y y').f g ⊗ₜ[k] ((E.sewNegative y).map x x').f f) =
      (F.C.comp (obj (x, y)) (obj (x, y')) (obj (x', y'))).f
        (((E.sewNegative y').map x x').f f ⊗ₜ[k] ((E.sewPositive x).map y y').f g) :=
  fill_orders_strict_of_deg_zero (E.bankSewing E.vacuumProfile) hf_mem hg_mem hzero

/-- Bundled longitudinal wire section in an annular band movie, guaranteeing exterior
survival against any finite disjoint family of simply connected closed ball inputs
(F l.354–368, 2704–2717, 2770–2772). -/
structure LongitudinalWirePackage (W : Type) [TopologicalSpace W] where
  /-- Longitudinal projection onto the circle. -/
  longitude : C(W, Circle)
  /-- Wire embedding parameterized by the longitudinal circle. -/
  wire : C(Circle, W)
  /-- The wire is a section of the longitudinal projection. -/
  sectionEq : ∀ z, longitude (wire z) = z

namespace LongitudinalWirePackage

variable {W : Type} [TopologicalSpace W]

/-- A longitudinal wire cannot lie inside a single simply connected input aperture
(F l.2712–2717, 2770–2772). -/
theorem not_in_aperture (L : LongitudinalWirePackage W) (U : Set W)
    [SimplyConnectedSpace U] : ¬ range L.wire ⊆ U :=
  PageDisk.longitude_not_in_aperture L.longitude L.wire L.sectionEq U

/-- Against any finite disjoint collection of closed simply connected ball inputs,
the longitudinal wire retains at least one exterior point (F l.354–368, 2770–2772). -/
theorem meets_exterior (L : LongitudinalWirePackage W) {J : Type} [Finite J]
    (U : J → Set W) [∀ j, SimplyConnectedSpace (U j)]
    (closed : ∀ j, IsClosed (U j))
    (disj : Pairwise (fun i j => Disjoint (U i) (U j))) :
    ∃ z, ∀ j, L.wire z ∉ U j :=
  PageDisk.longitude_meets_exterior L.longitude L.wire L.sectionEq U closed disj

/-- Both wires of the oppositely oriented core cylinder retain exterior points at
every movie time against any finite disjoint family of closed simply connected balls
(F l.2704–2714, 2770–2772, X l.1748–1760). -/
theorem coreCylinder_wires_survive (p q : Annular.MeridionalCut.Disk) (t : I)
    {J : Type} [Finite J]
    (U : J → Set (I × Annular.MeridionalCut.SolidTorus))
    [∀ j, SimplyConnectedSpace (U j)]
    (closed : ∀ j, IsClosed (U j))
    (disj : Pairwise (fun i j => Disjoint (U i) (U j))) :
    (∃ z : Circle, (t, z, p) ∈ (Annular.MeridionalCut.coreCylinder p q).carrier ∧
        ∀ j, (t, z, p) ∉ U j) ∧
      (∃ z : Circle, (t, z, q) ∈ (Annular.MeridionalCut.coreCylinder p q).carrier ∧
        ∀ j, (t, z, q) ∉ U j) :=
  ⟨PageDisk.coreCylinder_meets_exterior p q t U closed disj p (by simp),
    PageDisk.coreCylinder_meets_exterior p q t U closed disj q (by simp)⟩

end LongitudinalWirePackage

end OmittedDiskRestoration

/-! ## 3. Length-zero birth placement, Koszul bank-order positivity, and mixed-width cone passage -/

section BirthBankMixedWidth

open Metric CategoryTheory Limits Pretriangulated Strict.LowerWidth
open scoped TensorProduct

/-- Bundled length-zero disk-birth placement inside a marked excision, connecting a
local `FoamCat` cup to the common face Hom complex and two-sided cap bar
(F l.254–266, 578–586, 692–698, 1272–1283). -/
structure LiftedBirthPlacementPackage
    {k R : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
    {P : Gl2.Pigments R} {B : Type}
    {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation}
    {T : ThomModel} {S : cut.Seam} {F : FaceTheory k o cut T}
    {C : S.ProductCollar} (E : MarkedExcision F C) where
  /-- The lifted cut tangle before the disk birth. -/
  sourceLink : F.Link
  /-- The lifted cut tangle after the disk birth. -/
  targetLink : F.Link
  /-- The shared lifted seam configuration. -/
  seamConf : E.bands.Conf
  /-- Negative-bank piece tangle before birth. -/
  negBefore : S.PieceTangle .neg (E.profile seamConf)
  /-- Negative-bank piece tangle after birth. -/
  negAfter : S.PieceTangle .neg (E.profile seamConf)
  /-- Stationary positive-bank spectator tangle. -/
  posSpectator : S.PieceTangle .pos (E.profile seamConf)
  /-- Reading of the source link across the product collar. -/
  readSource : C.Reading sourceLink (E.profile seamConf) negBefore posSpectator
  /-- Reading of the target link across the product collar. -/
  readTarget : C.Reading targetLink (E.profile seamConf) negAfter posSpectator
  /-- Local crossingless foam object receiving the bare circle birth. -/
  foamObj : Gl2.Tangle.FoamCat P k B
  /-- Local disk-to-negative-bank dg functor. -/
  diskToBank : DGCat.DGFunctor (MarkedExcision.birthDisk foamObj) (E.negative.Cat seamConf)
  /-- Identification of the empty-disk source object in the negative bank. -/
  emptyObj : diskToBank.obj false = E.negObj seamConf negBefore
  /-- Identification of the born-circle target object in the negative bank. -/
  circleObj : diskToBank.obj true = E.negObj seamConf negAfter

namespace LiftedBirthPlacementPackage

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R} {B : Type}
  {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation}
  {T : ThomModel} {S : cut.Seam} {F : FaceTheory k o cut T}
  {C : S.ProductCollar} {E : MarkedExcision F C}

/-- The chain map placing the local birth Hom into the lifted face Hom complex. -/
def placement (bp : LiftedBirthPlacementPackage (P := P) (B := B) E) :
    GComplex.Hom ((MarkedExcision.birthDisk bp.foamObj).Hom false true)
      (F.C.Hom (F.obj bp.sourceLink) (F.obj bp.targetLink)) :=
  E.birthPlacement bp.readSource bp.readTarget bp.foamObj bp.diskToBank
    bp.emptyObj bp.circleObj

/-- The placed cohomology class of the Morse birth cup with scalar phase `phase`. -/
def placedClass (bp : LiftedBirthPlacementPackage (P := P) (B := B) E) (phase : k) :
    (F.C.Hom (F.obj bp.sourceLink) (F.obj bp.targetLink)).H :=
  E.placedBirth bp.readSource bp.readTarget bp.foamObj bp.diskToBank
    bp.emptyObj bp.circleObj phase

/-- The placed birth class sits in bidegree `(0, -1)` (F l.1200, 1272–1283). -/
theorem placedClass_deg (bp : LiftedBirthPlacementPackage (P := P) (B := B) E)
    (phase : k) :
    bp.placedClass phase ∈
      (F.C.Hom (F.obj bp.sourceLink) (F.obj bp.targetLink)).Hdeg 0 (-1) :=
  E.placedBirth_deg bp.readSource bp.readTarget bp.foamObj bp.diskToBank
    bp.emptyObj bp.circleObj phase

/-- The placed birth class is linear in its scalar phase:
`placedClass phase = phase • placedClass 1`. -/
theorem placedClass_eq_smul_one (bp : LiftedBirthPlacementPackage (P := P) (B := B) E)
    (phase : k) :
    bp.placedClass phase = phase • bp.placedClass 1 := by
  simp [placedClass, MarkedExcision.placedBirth, map_smul]

/-- The placed birth class vanishes at phase zero. -/
theorem placedClass_zero (bp : LiftedBirthPlacementPackage (P := P) (B := B) E) :
    bp.placedClass 0 = 0 := by
  rw [placedClass_eq_smul_one, zero_smul]

/-- The placed birth class is additive in its scalar phase. -/
theorem placedClass_add (bp : LiftedBirthPlacementPackage (P := P) (B := B) E)
    (phase₁ phase₂ : k) :
    bp.placedClass (phase₁ + phase₂) = bp.placedClass phase₁ + bp.placedClass phase₂ := by
  rw [placedClass_eq_smul_one, add_smul, ← placedClass_eq_smul_one, ← placedClass_eq_smul_one]

/-- The placed birth class balances identically across the two-sided cap bar
(F l.692–698). -/
theorem balance (bp : LiftedBirthPlacementPackage (P := P) (B := B) E)
    (phase : k) (M : F.C.RightModule) (L : F.C.LeftModule)
    (m : (M.obj (F.obj bp.targetLink)).H) (x : (L.obj (F.obj bp.sourceLink)).H) :
    (DGCat.barPair M L (F.obj bp.targetLink)).mapH₂ m
        ((L.act (F.obj bp.sourceLink) (F.obj bp.targetLink)).mapH₂
          (bp.placedClass phase) x) =
      (DGCat.barPair M L (F.obj bp.sourceLink)).mapH₂
        ((M.act (F.obj bp.sourceLink) (F.obj bp.targetLink)).mapH₂ m
          (bp.placedClass phase)) x :=
  E.placedBirth_balance bp.readSource bp.readTarget bp.foamObj bp.diskToBank
    bp.emptyObj bp.circleObj phase M L m x

/-- A single nonzero balanced pairing uniquely determines the birth phase across the
two cap sides (F l.692–698, 1272–1283). -/
theorem balance_iff_phase_eq (bp : LiftedBirthPlacementPackage (P := P) (B := B) E)
    (phaseNeg phasePos : k) (M : F.C.RightModule) (L : F.C.LeftModule)
    (m : (M.obj (F.obj bp.targetLink)).H) (x : (L.obj (F.obj bp.sourceLink)).H)
    (nonzero : (DGCat.barPair M L (F.obj bp.targetLink)).mapH₂ m
      ((L.act (F.obj bp.sourceLink) (F.obj bp.targetLink)).mapH₂
        (bp.placedClass 1) x) ≠ 0) :
    (DGCat.barPair M L (F.obj bp.targetLink)).mapH₂ m
        ((L.act (F.obj bp.sourceLink) (F.obj bp.targetLink)).mapH₂
          (bp.placedClass phaseNeg) x) =
      (DGCat.barPair M L (F.obj bp.sourceLink)).mapH₂
        ((M.act (F.obj bp.sourceLink) (F.obj bp.targetLink)).mapH₂ m
          (bp.placedClass phasePos)) x ↔ phaseNeg = phasePos :=
  E.placedBirth_balance_iff_phase_eq bp.readSource bp.readTarget bp.foamObj bp.diskToBank
    bp.emptyObj bp.circleObj phaseNeg phasePos M L m x nonzero

/-- Evaluating the negative-bank placement on a product band inserts the negative
arrow paired with the stationary positive-bank identity (F l.254–266, 578–586). -/
theorem negativePlacement_product_eval (bp : LiftedBirthPlacementPackage (P := P) (B := B) E)
    (band : C.BandTangle (E.profile bp.seamConf) (E.profile bp.seamConf))
    (hprod : band.IsProduct)
    {x y : (E.negative.Cat bp.seamConf).Obj}
    (f : ((E.negative.Cat bp.seamConf).Hom x y).V) :
    let z := E.posObj bp.seamConf bp.posSpectator
    let e := (E.band_unit bp.seamConf band hprod).symm
    ((E.negativePlacement bp.posSpectator).map x y).f f =
      (E.insert (x := ⟨bp.seamConf, x, z⟩) (y := ⟨bp.seamConf, y, z⟩) band).f
        ((E.negative.castCoefficient x y e).f ((E.negative.bankCoefficient x y).f f) ⊗ₜ[k]
          (E.positive.castCoefficient z z e).f
            ((E.positive.bankCoefficient z z).f ((E.positive.Cat bp.seamConf).id z))) :=
  E.negativePlacement_onProduct bp.posSpectator band hprod f

end LiftedBirthPlacementPackage

/-- Every filling lying strictly on the positive side of a cut is automatically
transverse to the cutting face (F l.272–279, X l.269–272). -/
theorem transverseAt_of_isPositive {X : ClosedSmooth4} {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X}
    (F : Filling H X o c) (cut : Cut X) (hpos : F.IsPositive cut) :
    F.TransverseAt cut where
  balls_clear i := Set.disjoint_left.mpr fun x hx hface => by
    rcases hx with ⟨y, hy, rfl⟩
    have hgt : 0 < cut.f (F.chart i y) := hpos.2 i y hy
    have heq : cut.f (F.chart i y) = 0 := hface
    linarith
  sheet_transverse x hx hzero :=
    False.elim ((ne_of_gt (hpos.1 x hx)) hzero)

/-- Replacing the ball labels of a positive filling preserves positivity (the geometry
is unchanged). -/
theorem isPositive_with_label {X : ClosedSmooth4} {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X}
    (F : Filling H X o c) (cut : Cut X) (hpos : F.IsPositive cut)
    (label' : ∀ i, H (F.link i)) :
    ({ F with label := label' } : Filling H X o c).IsPositive cut :=
  hpos

/-- Bundled positive-side filling data for Koszul-sign-free marked cap pairing
(F l.199–209, 272–279, X l.269–272). -/
structure PositiveBankOrderPackage {k : Type} [Field k] {L : LasagnaTheory k}
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
    {face : FaceTheory k o cut T} (caps : MarkedCutCaps k L face) where
  /-- The filling on the closed four-manifold. -/
  filling : Filling L.algebra.H X o (SurfaceData.empty X)
  /-- Witness that the surface and all input balls lie in `{cut.f > 0}`. -/
  isPositive : filling.IsPositive cut
  /-- Integral Thom lift on the exterior of the input balls. -/
  lift : FramedLift T (filling.surface.pullback (Subtype.val : filling.Exterior → X))

namespace PositiveBankOrderPackage

variable {k : Type} [Field k] {L : LasagnaTheory k}
  {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
  {face : FaceTheory k o cut T} {caps : MarkedCutCaps k L face}

/-- The automatic transversality witness induced by positivity. -/
theorem transverse (P : PositiveBankOrderPackage caps) : P.filling.TransverseAt cut :=
  transverseAt_of_isPositive P.filling cut P.isPositive

/-- The bank ordering permutation is the identity on a positive filling
(F l.272–279, X l.269–272). -/
theorem bankOrder_eq_refl (P : PositiveBankOrderPackage caps) :
    (P.filling.bankOrder cut).val = Equiv.refl _ :=
  P.filling.bankOrder_of_isPositive cut P.isPositive

/-- For any homological degree tuple, original-order pairing equals cut-order pairing
without any Koszul reordering sign (F l.272–279, X l.269–272). -/
theorem pairInOriginalOrder_eq (P : PositiveBankOrderPackage caps)
    (degree : Fin P.filling.n → ℤ) :
    caps.pairInOriginalOrder P.filling P.transverse P.lift degree =
      caps.pairInCutOrder P.filling P.transverse P.lift :=
  caps.pairInOriginalOrder_of_isPositive P.filling P.transverse P.lift degree P.isPositive

open Classical in
/-- On a positive filling, decomposing arbitrary labels by homological degree produces
an unweighted (sign-free) sum of cut-order pairings over the homogeneous components
(F l.199–209, 272–279). -/
theorem pairByHomologicalDegree_eq_cutOrder_sum (P : PositiveBankOrderPackage caps)
    (grade : ∀ ℓ, ℤ → Submodule k (L.algebra.H ℓ))
    (internal : ∀ ℓ, DirectSum.IsInternal (grade ℓ)) :
    letI := fun i : Fin P.filling.n => (internal (P.filling.link i)).chooseDecomposition
    let components := fun i : Fin P.filling.n =>
      DirectSum.decompose (grade (P.filling.link i)) (P.filling.label i)
    caps.pairByHomologicalDegree grade internal P.filling P.transverse P.lift =
      ∑ degree ∈ Fintype.piFinset (fun i => (components i).support),
        let G : Filling L.algebra.H X o (SurfaceData.empty X) :=
          { P.filling with label := fun i => (components i (degree i)).val }
        caps.pairInCutOrder G ⟨P.transverse.balls_clear, P.transverse.sheet_transverse⟩
          P.lift := by
  simp only [MarkedCutCaps.pairByHomologicalDegree]
  refine Finset.sum_congr rfl fun degree _ => ?_
  let := fun i : Fin P.filling.n => (internal (P.filling.link i)).chooseDecomposition
  let components := fun i : Fin P.filling.n =>
    DirectSum.decompose (grade (P.filling.link i)) (P.filling.label i)
  let G : Filling L.algebra.H X o (SurfaceData.empty X) :=
    { P.filling with label := fun i => (components i (degree i)).val }
  exact caps.pairInOriginalOrder_of_isPositive G
    ⟨P.transverse.balls_clear, P.transverse.sheet_transverse⟩ P.lift degree
    (isPositive_with_label P.filling cut P.isPositive _)

/-- On a positive filling inside a `ClosedEvaluation`, the transverse cut evaluation
agrees directly with the vacuum positive-cap length-zero pairing
(F l.275–280, X l.269–272). -/
theorem closedEvaluation_pair_eq_pos (E : ClosedEvaluation k L X o cut)
    (P : PositiveBankOrderPackage E.caps) :
    E.caps.pair P.filling P.transverse P.lift =
      (DGCat.barPair E.caps.pos E.caps.neg E.face.vacObj).mapH₂
        ((E.caps.pos.obj E.face.vacObj).cls
          (E.pos P.filling P.isPositive) (E.pos_closed P.filling P.isPositive))
        ((E.caps.neg.obj E.face.vacObj).cls E.emptyNeg E.emptyNeg_closed) :=
  (E.evalFilling_cut P.filling P.transverse P.lift).symm.trans
    (E.evalFilling_pos P.filling P.isPositive)

end PositiveBankOrderPackage

/-- Bundled mixed-half stacking setup at a lower-width face inside a perfect-page
triangulated model (F l.2389–2392, 2491–2496, 2920–2923). -/
structure MixedWidthConePackage
    {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T}
    (P : SweepPerfectPage (F := F)) (G : SweepFaceGeometry F)
    {A B : Type*} [Category* A] [HasZeroObject A] [HasShift A ℤ] [Preadditive A]
    [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
    [Category* B] [HasZeroObject B] [HasShift B ℤ] [Preadditive B]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
    (stack : A ⥤ B ⥤ P.Cat)
    [∀ x, (stack.obj x).CommShift ℤ] [∀ x, (stack.obj x).IsTriangulated]
    [∀ y, (stack.flip.obj y).CommShift ℤ] [∀ y, (stack.flip.obj y).IsTriangulated] where
  /-- Generator predicate on the lower half. -/
  below : ObjectProperty A
  /-- Generator predicate on the upper half. -/
  above : ObjectProperty B
  /-- Adapted lifted presentation at which lower width is measured. -/
  presentation : G.geometry.AdaptedPresentation
  /-- Designated cut index. -/
  cutIdx : Fin G.geometry.numCuts
  /-- Designated primary color index. -/
  colorIdx : Fin G.geometry.numColors
  /-- Stacking any lower generator with any upper generator lands in the geometric
  lower-width blue generators. -/
  blueGenerators : ∀ x, below x → ∀ y, above y →
    P.generators G presentation cutIdx colorIdx ((stack.obj x).obj y)

namespace MixedWidthConePackage

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
  {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T}
  {P : SweepPerfectPage (F := F)} {G : SweepFaceGeometry F}
  {A B : Type*} [Category* A] [HasZeroObject A] [HasShift A ℤ] [Preadditive A]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [Category* B] [HasZeroObject B] [HasShift B ℤ] [Preadditive B]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  {stack : A ⥤ B ⥤ P.Cat}
  [∀ x, (stack.obj x).CommShift ℤ] [∀ x, (stack.obj x).IsTriangulated]
  [∀ y, (stack.flip.obj y).CommShift ℤ] [∀ y, (stack.flip.obj y).IsTriangulated]

/-- Stacking any two objects in the thick envelopes of the two halves lands in the
thick lower-width subcategory (F l.2491–2496, 2920–2923). -/
theorem stack_mem_lower (M : MixedWidthConePackage P G stack)
    {x : A} {y : B} (hx : thick M.below x) (hy : thick M.above y) :
    thick (P.generators G M.presentation M.cutIdx M.colorIdx) ((stack.obj x).obj y) :=
  P.mixed_stack_mem_lower G stack M.below M.above M.presentation M.cutIdx M.colorIdx
    M.blueGenerators hx hy

/-- Any distinguished triangle whose third object is isomorphic to a mixed-half stack
has its first arrow inverted in the lower-width Verdier quotient
(F l.2389–2392, 2920–2923). -/
theorem passage_trW (M : MixedWidthConePackage P G stack)
    {x : A} {y : B} (hx : thick M.below x) (hy : thick M.above y)
    {K : Triangle P.Cat} (hK : K ∈ distTriang P.Cat)
    (e : (stack.obj x).obj y ≅ K.obj₃) :
    (thick (P.generators G M.presentation M.cutIdx M.colorIdx)).trW K.mor₁ :=
  P.passage_of_mixed_cone G stack M.below M.above M.presentation M.cutIdx M.colorIdx
    M.blueGenerators hx hy hK e

/-- Mixed-width passage is invariant under arbitrary shifts of either half when the
source categories are triangulated (F l.2920–2923). -/
theorem passage_trW_of_shifts [IsTriangulated A] [IsTriangulated B]
    (M : MixedWidthConePackage P G stack)
    {x : A} {y : B} (hx : thick M.below x) (hy : thick M.above y) (m n : ℤ)
    {K : Triangle P.Cat} (hK : K ∈ distTriang P.Cat)
    (e : (stack.obj ((shiftFunctor A m).obj x)).obj ((shiftFunctor B n).obj y) ≅ K.obj₃) :
    (thick (P.generators G M.presentation M.cutIdx M.colorIdx)).trW K.mor₁ :=
  M.passage_trW
    ((thick M.below).le_shift m x hx)
    ((thick M.above).le_shift n y hy)
    hK e

/-- Composing two mixed-cone passage arrows stays inverted in the lower-width Verdier
quotient (F l.2389–2392, 2920–2923). -/
theorem passage_trW_comp (M : MixedWidthConePackage P G stack)
    {x₁ x₂ : A} {y₁ y₂ : B}
    (hx₁ : thick M.below x₁) (hy₁ : thick M.above y₁)
    (hx₂ : thick M.below x₂) (hy₂ : thick M.above y₂)
    {K₁ K₂ : Triangle P.Cat} (hK₁ : K₁ ∈ distTriang P.Cat) (hK₂ : K₂ ∈ distTriang P.Cat)
    (hmid : K₁.obj₂ = K₂.obj₁)
    (e₁ : (stack.obj x₁).obj y₁ ≅ K₁.obj₃) (e₂ : (stack.obj x₂).obj y₂ ≅ K₂.obj₃) :
    (thick (P.generators G M.presentation M.cutIdx M.colorIdx)).trW
      (K₁.mor₁ ≫ eqToHom hmid ≫ K₂.mor₁) := by
  have h1 := M.passage_trW hx₁ hy₁ hK₁ e₁
  have h2 := M.passage_trW hx₂ hy₂ hK₂ e₂
  have hmidW : (thick (P.generators G M.presentation M.cutIdx M.colorIdx)).trW (eqToHom hmid) :=
    ObjectProperty.trW_of_isIso _ (eqToHom hmid)
  exact MorphismProperty.comp_mem _ _ _ h1 (MorphismProperty.comp_mem _ _ _ hmidW h2)

/-- Discharging the leading-arrow Verdier invertibility clause of `SweepWidthClause`
from a distinguished triangle whose cone is a mixed-half stack
(F l.2485–2496, 2920–2923). -/
theorem leadingArrow_trW (M : MixedWidthConePackage P G stack)
    (R : SignedSweepReading (G.endComplex M.presentation))
    {x : A} {y : B} (hx : thick M.below x) (hy : thick M.above y)
    {K : Triangle P.Cat} (hK : K ∈ distTriang P.Cat)
    (hcone : (stack.obj x).obj y ≅ K.obj₃)
    (hsrc : P.obj (F.obj (G.link M.presentation)) ≅ K.obj₁)
    (htgt :
      (shiftFunctor P.Cat (2 * (M.presentation.width M.cutIdx M.colorIdx : ℤ))).obj
        ((P.quantumShift (-(2 * (M.presentation.width M.cutIdx M.colorIdx : ℤ)))).obj
          (P.obj (F.obj (G.link M.presentation)))) ≅ K.obj₂)
    (hcomm : P.leadingArrow G M.presentation M.cutIdx M.colorIdx R ≫ htgt.hom =
      hsrc.hom ≫ K.mor₁) :
    (thick (P.generators G M.presentation M.cutIdx M.colorIdx)).trW
      (P.leadingArrow G M.presentation M.cutIdx M.colorIdx R) := by
  have hmor : P.leadingArrow G M.presentation M.cutIdx M.colorIdx R =
      hsrc.hom ≫ K.mor₁ ≫ htgt.inv := by
    rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hmor]
  exact MorphismProperty.comp_mem _ _ _
    (ObjectProperty.trW_of_isIso _ hsrc.hom)
    (MorphismProperty.comp_mem _ _ _
      (M.passage_trW hx hy hK hcone)
      (ObjectProperty.trW_of_isIso _ htgt.inv))

end MixedWidthConePackage

end BirthBankMixedWidth

/-! ## 4. Annular bend-graph straightening and cable-slide geometry -/

section AnnularBendAndCableSlide

open Set Topology TauCeti
open scoped Manifold ContDiff unitInterval

/-- Bundled smooth time-profile for straightening an annular product bend graph and
its reflected partner (F l.2669–2687). -/
structure AnnularBendStraighteningPackage where
  /-- Smooth time profile on the short annulus `Circle × ℝ`. -/
  profile : SweepGeometry.AnnularBendGraph.Annulus → ℝ
  /-- Smoothness of the time profile. -/
  smooth : ContMDiff SweepGeometry.AnnularBendGraph.annulusModel 𝓘(ℝ) ∞ profile

namespace AnnularBendStraighteningPackage

open SweepGeometry.AnnularBendGraph

/-- The time-parameterized straightening diffeomorphism family. -/
def family (B : AnnularBendStraighteningPackage) (t : ℝ) :
    Ambient ≃ₘ⟮ambientModel, ambientModel⟯ Ambient :=
  straighten B.profile B.smooth t

/-- The reflected profile obtained by reversing the angular core of the annulus. -/
def reflected (B : AnnularBendStraighteningPackage) : AnnularBendStraighteningPackage where
  profile z := B.profile (z.1⁻¹, z.2)
  smooth := B.smooth.comp smooth_reverse

/-- Reflection on ambient normal-tube coordinates is involutive. -/
theorem reflect_involutive : Function.Involutive reflect := by
  intro p
  simp [reflect]

/-- At parameter `t = 1`, straightening carries the framed tube of `profile` to the
monotone untwisted transport tube `Prod.snd` (F l.2669–2675). -/
theorem straighten_one_tube (B : AnnularBendStraighteningPackage)
    (z : Annulus) (v : ℝ × ℝ) :
    B.family 1 (tube B.profile z v) = tube Prod.snd z v := by
  rw [family, straighten_tube]
  simp [tube]

/-- Straightening commutes pointwise with angular reflection on the ambient tube
(F l.2676–2684). -/
theorem reflect_comm (B : AnnularBendStraighteningPackage) (t : ℝ) (p : Ambient) :
    reflect (B.family t p) = B.reflected.family t (reflect p) :=
  reflect_straighten B.smooth t p

/-- Both triangle graphs (original and independently perturbed reflected partner)
straighten at `t = 1` to ordinary untwisted transport (F l.2669–2687). -/
theorem both_triangles_straighten (B B' : AnnularBendStraighteningPackage)
    (z : Annulus) (v : ℝ × ℝ) :
    B.family 1 (tube B.profile z v) = tube Prod.snd z v ∧
      B'.reflected.family 1 (reflect (tube B'.profile z v)) = reflect (tube Prod.snd z v) :=
  both_triangles B.smooth B'.smooth z v

/-- Pulling back a framed lift along the localized straightening diffeotopy yields a
compactly supported lift isotopy inside `U` that matches `familyLift` on `I × A` and
stays pointwise fixed on all product ends `profile z = z.2` (F l.2665–2678). -/
theorem exists_supported_familyLift (B : AnnularBendStraighteningPackage)
    {T : ThomModel} {S : SurfaceData Ambient} (L : FramedLift T S)
    {A U : Set Ambient} (hA : IsCompact A) (hU : IsOpen U)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ A, B.family t p ∈ U) :
    ∃ (Φ : Diffeotopy ambientModel ∞ Ambient) (K : Set Ambient),
      IsCompact K ∧ K ⊆ U ∧
      let LΦ : FramedLift T (S.pullback fun p : I × Ambient => Φ p) :=
        L.pullback ⟨Φ, continuous_snd.comp Φ.toDiffeomorph.continuous⟩
      (∀ (t : I) (p : Ambient), p ∉ K →
        LΦ.collapse (t, p) = L.collapse p ∧
          ∀ u, LΦ.path (u, t, p) = L.path (u, p)) ∧
      (∀ (t : I) (p : Ambient), B.profile p.1.1 = p.1.1.2 →
        LΦ.collapse (t, p) = L.collapse p ∧
          ∀ u, LΦ.path (u, t, p) = L.path (u, p)) ∧
      (∀ (t : I), ∀ p ∈ A,
        LΦ.collapse (t, p) = (familyLift B.smooth L).collapse (t, p) ∧
          ∀ u, LΦ.path (u, t, p) = (familyLift B.smooth L).path (u, t, p)) := by
  obtain ⟨Φ, K, hK, hKU, hout, _, hfixed, hmove⟩ :=
    exists_supported_straighten B.smooth hA hU htrack
  refine ⟨Φ, K, hK, hKU, ?_, ?_, ?_⟩
  · intro t p hp
    have hEq := hout t p hp
    exact ⟨congrArg L.collapse hEq, fun u => congrArg (fun q => L.path (u, q)) hEq⟩
  · intro t p hp
    have hEq := hfixed t p hp
    exact ⟨congrArg L.collapse hEq, fun u => congrArg (fun q => L.path (u, q)) hEq⟩
  · intro t p hp
    have hEq := hmove t p hp
    exact ⟨congrArg L.collapse hEq, fun u => congrArg (fun q => L.path (u, q)) hEq⟩

end AnnularBendStraighteningPackage

/-- Bundled Morse-subdivided cable-slide geometry across a cut torus collar, with a
uniform positive radius valid on every closed height step (F l.2704–2707, 2736–2745). -/
structure CableSlideGeometryPackage {M : Type} [TopologicalSpace M] [T2Space M]
    {T : ThomModel} {G : SweepGeometry M T}
    (p : G.LiftedPresentation) (t : Fin G.numCuts) (d : ℤ) where
  /-- Monotone height subdivision sequence across `[-1/2, 1/2]`. -/
  heights : ℕ → SweepGeometry.BandHeight
  /-- Number of closed height steps reaching `1/2`. -/
  steps : ℕ
  /-- Chosen starting angular cut for each step. -/
  cuts : ℕ → Circle
  /-- Uniform positive cable radius valid across all steps. -/
  radius : SweepGeometry.CableRadius
  /-- The subdivision starts at `-1/2`. -/
  startEq : (heights 0 : ℝ) = -(1 / 2)
  /-- The height sequence is monotone. -/
  monotone : Monotone heights
  /-- The subdivision reaches `1/2` at step `steps`. -/
  stopEq : (heights steps : ℝ) = 1 / 2
  /-- The uniform radius is strictly positive. -/
  radiusPos : 0 < radius.val
  /-- Every positive radius up to `radius` clears all colored wires on every step. -/
  clearOnSteps :
    ∀ n < steps, ∀ s ∈ Icc (heights n) (heights (n + 1)),
      ∀ (v : SweepGeometry.CableRadius), 0 < v.val → v.val ≤ radius.val →
        ∀ z i, SweepGeometry.cableMovie (G := G) t d (v, s, cuts n, z) ∉ p.wire i

namespace CableSlideGeometryPackage

variable {M : Type} [TopologicalSpace M] [T2Space M] {T : ThomModel}
  {G : SweepGeometry M T} {p : G.LiftedPresentation} {t : Fin G.numCuts} {d : ℤ}

/-- Construct a `CableSlideGeometryPackage` directly from Morse level-set finiteness
via `LiftedPresentation.exists_cable_slide` (F l.2704–2707, 2736–2745). -/
def ofMorse (hm : ∀ (s : SweepGeometry.BandHeight) i, (p.feet t s i).Finite) :
    CableSlideGeometryPackage p t d :=
  let h := p.exists_cable_slide t d hm
  { heights := h.choose
    steps := h.choose_spec.choose
    cuts := h.choose_spec.choose_spec.choose
    radius := h.choose_spec.choose_spec.choose_spec.choose
    startEq := h.choose_spec.choose_spec.choose_spec.choose_spec.1
    monotone := h.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    stopEq := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
    radiusPos := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
    clearOnSteps := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2 }

/-- Every positive-radius frame of the cable slide is a closed embedded circle in `M`
(F l.2738–2742). -/
theorem frame_isClosedEmbedding (C : CableSlideGeometryPackage p t d)
    (n : ℕ) (s : SweepGeometry.BandHeight)
    (v : SweepGeometry.CableRadius) (hv : 0 < v.val) :
    Topology.IsClosedEmbedding
      (fun z : Circle => SweepGeometry.cableMovie (G := G) t d (v, s, C.cuts n, z)) :=
  SweepGeometry.cableMovie_embedded (G := G) t d v hv s (C.cuts n)

/-- Two distinct positive radii in `(0, C.radius]` trace pairwise disjoint embedded
parallel knots that both miss every colored wire on each closed height step
(F l.2704–2707, 2736–2745). -/
theorem parallel_frames_disjoint_and_clear (C : CableSlideGeometryPackage p t d)
    {n : ℕ} (hn : n < C.steps) {s : SweepGeometry.BandHeight}
    (hs : s ∈ Icc (C.heights n) (C.heights (n + 1)))
    {v₁ v₂ : SweepGeometry.CableRadius}
    (hv₁ : 0 < v₁.val) (hv₂ : 0 < v₂.val)
    (hle₁ : v₁.val ≤ C.radius.val) (hle₂ : v₂.val ≤ C.radius.val)
    (hne : v₁ ≠ v₂) :
    Disjoint
      (range fun z : Circle => SweepGeometry.cableMovie (G := G) t d (v₁, s, C.cuts n, z))
      (range fun z : Circle => SweepGeometry.cableMovie (G := G) t d (v₂, s, C.cuts n, z)) ∧
    (∀ i, Disjoint
      (range fun z : Circle => SweepGeometry.cableMovie (G := G) t d (v₁, s, C.cuts n, z))
      (p.wire i)) ∧
    (∀ i, Disjoint
      (range fun z : Circle => SweepGeometry.cableMovie (G := G) t d (v₂, s, C.cuts n, z))
      (p.wire i)) := by
  refine ⟨Set.disjoint_left.mpr ?_, ?_, ?_⟩
  · rintro _ ⟨z₁, rfl⟩ ⟨z₂, hEq⟩
    exact hne (SweepGeometry.cableMovie_ribbon (G := G) t hv₁ hv₂ s (C.cuts n) z₁ z₂ hEq.symm).1
  · intro i
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, rfl⟩ hmem
    exact C.clearOnSteps n hn s hs v₁ hv₁ hle₁ z i hmem
  · intro i
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, rfl⟩ hmem
    exact C.clearOnSteps n hn s hs v₂ hv₂ hle₂ z i hmem

/-- A half-radius inner parallel `C.radius / 2` is strictly positive, distinct from
`C.radius`, and lies inside `CableRadius` (F l.2704–2707, 2736–2745). -/
def halfRadius (C : CableSlideGeometryPackage p t d) : SweepGeometry.CableRadius :=
  ⟨C.radius.val / 2, by
    have hr := C.radius.property
    have hpos := C.radiusPos
    exact ⟨by linarith [hr.1, hpos], by linarith [hr.2, hpos]⟩⟩

/-- The outer cable at `C.radius` and its inner parallel at `C.halfRadius` are both
closed embeddings, pairwise disjoint, and clear of all colored wires throughout every
step of the Morse subdivision (F l.2704–2707, 2736–2745). -/
theorem outer_and_half_parallels_valid (C : CableSlideGeometryPackage p t d)
    {n : ℕ} (hn : n < C.steps) {s : SweepGeometry.BandHeight}
    (hs : s ∈ Icc (C.heights n) (C.heights (n + 1))) :
    Topology.IsClosedEmbedding
      (fun z : Circle => SweepGeometry.cableMovie (G := G) t d (C.radius, s, C.cuts n, z)) ∧
    Topology.IsClosedEmbedding
      (fun z : Circle => SweepGeometry.cableMovie (G := G) t d (C.halfRadius, s, C.cuts n, z)) ∧
    Disjoint
      (range fun z : Circle =>
        SweepGeometry.cableMovie (G := G) t d (C.radius, s, C.cuts n, z))
      (range fun z : Circle =>
        SweepGeometry.cableMovie (G := G) t d (C.halfRadius, s, C.cuts n, z)) ∧
    (∀ i, Disjoint
      (range fun z : Circle =>
        SweepGeometry.cableMovie (G := G) t d (C.radius, s, C.cuts n, z))
      (p.wire i)) ∧
    (∀ i, Disjoint
      (range fun z : Circle =>
        SweepGeometry.cableMovie (G := G) t d (C.halfRadius, s, C.cuts n, z))
      (p.wire i)) := by
  have hhalfPos : 0 < C.halfRadius.val := half_pos C.radiusPos
  have hhalfLe : C.halfRadius.val ≤ C.radius.val := half_le_self C.radiusPos.le
  have hne : C.radius ≠ C.halfRadius := fun h => by
    have hv : C.radius.val = C.radius.val / 2 := congrArg Subtype.val h
    linarith [C.radiusPos]
  obtain ⟨hdisj, hclear1, hclear2⟩ :=
    C.parallel_frames_disjoint_and_clear hn hs C.radiusPos hhalfPos le_rfl hhalfLe hne
  exact ⟨C.frame_isClosedEmbedding n s C.radius C.radiusPos,
    C.frame_isClosedEmbedding n s C.halfRadius hhalfPos,
    hdisj, hclear1, hclear2⟩

end CableSlideGeometryPackage

/-- Combined bend-graph straightening and cut-torus cable-slide geometry package
(F l.2669–2687, 2704–2707, 2736–2745). -/
structure AnnularBendAndCableSlide {M : Type} [TopologicalSpace M] [T2Space M]
    {T : ThomModel} {G : SweepGeometry M T}
    (p : G.LiftedPresentation) (t : Fin G.numCuts) (d : ℤ) where
  /-- The local annular bend-graph straightening package. -/
  bend : AnnularBendStraighteningPackage
  /-- The cut-torus Morse cable-slide geometry package. -/
  slide : CableSlideGeometryPackage p t d

namespace AnnularBendAndCableSlide

variable {M : Type} [TopologicalSpace M] [T2Space M] {T : ThomModel}
  {G : SweepGeometry M T} {p : G.LiftedPresentation} {t : Fin G.numCuts} {d : ℤ}

/-- Construct the combined bend-graph and cable-slide geometry package from a smooth
annular time profile and Morse finiteness of level-set feet. -/
def ofSmoothAndMorse (h : SweepGeometry.AnnularBendGraph.Annulus → ℝ)
    (hh : ContMDiff SweepGeometry.AnnularBendGraph.annulusModel 𝓘(ℝ) ∞ h)
    (hm : ∀ (s : SweepGeometry.BandHeight) i, (p.feet t s i).Finite) :
    AnnularBendAndCableSlide p t d where
  bend := ⟨h, hh⟩
  slide := CableSlideGeometryPackage.ofMorse hm

/-- Joint certificate: the bend graph straightens to untwisted transport relative to
its product ends while the outer and half-radius parallel cables stay embedded,
disjoint, and clear of all colored wires across every step of the cut collar. -/
theorem joint_straightening_and_slide_certificate
    (J : AnnularBendAndCableSlide p t d)
    (z : SweepGeometry.AnnularBendGraph.Annulus) (v : ℝ × ℝ)
    {n : ℕ} (hn : n < J.slide.steps) {s : SweepGeometry.BandHeight}
    (hs : s ∈ Icc (J.slide.heights n) (J.slide.heights (n + 1))) :
    J.bend.family 1 (SweepGeometry.AnnularBendGraph.tube J.bend.profile z v) =
        SweepGeometry.AnnularBendGraph.tube Prod.snd z v ∧
      Disjoint
        (range fun w : Circle =>
          SweepGeometry.cableMovie (G := G) t d (J.slide.radius, s, J.slide.cuts n, w))
        (range fun w : Circle =>
          SweepGeometry.cableMovie (G := G) t d (J.slide.halfRadius, s, J.slide.cuts n, w)) ∧
      (∀ i, Disjoint
        (range fun w : Circle =>
          SweepGeometry.cableMovie (G := G) t d (J.slide.radius, s, J.slide.cuts n, w))
        (p.wire i)) := by
  obtain ⟨_, _, hdisj, hclear, _⟩ := J.slide.outer_and_half_parallels_valid hn hs
  exact ⟨J.bend.straighten_one_tube z v, hdisj, hclear⟩

end AnnularBendAndCableSlide

end AnnularBendAndCableSlide

end ExoticS4.Gluing.OmittedDiskThomLiftAssembly
