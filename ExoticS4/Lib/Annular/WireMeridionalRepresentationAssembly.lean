module

public import ExoticS4.Lib.Annular.WireAssembly
public import ExoticS4.Lib.Annular.MovingWireReduction
public import ExoticS4.Lib.Annular.MovingWireResidueCut
public import ExoticS4.Lib.Annular.TwoWireTurnMovie
public import ExoticS4.Lib.Annular.ReflectedMeridian
public import ExoticS4.Lib.Annular.MeridianMatrixTrace
public import ExoticS4.Lib.Annular.MeridionalSubdivision
public import ExoticS4.Lib.Annular.RealizationProjection
public import ExoticS4.Lib.Annular.TraceSpecialization
public import ExoticS4.Lib.Annular.ReducedRecut

/-!
# Wire-meridional representation, projection, geometry, and trace-recut assembly

Pure-library assembly unifying Paper X Section 7 (l.3890–3896, 4330–4436, 4685–4702;
C9 interface) and Paper F (l.254–266, 569–576, 820–825, 1196–1223, 1272–1283,
1599–1637, 3757–3769) across four bridged components:

1. **Forward arc-group wire representation and uniqueness (`ForwardWireReconstruction`)**:
   Assembles `WireAssembly`, `MovingWireReduction`, and `MovingWireResidueCut` so that
   `H¹ = 0` forces constant-determinant forward loop-group actions uniquely determined
   by their finite-jet core specializations, builds `ForwardWireReconstruction` from any
   representable `HeartReconstruction` (recovering `DetectsWireJet`), and connects free
   dual-number fiber placements to postcomposition with `HeartReconstruction.toCore`.
2. **Monoidal realization projection and defect-residue adjunction package**:
   Combines `RealizationProjection` (`imageExactPairing`, `realizationProjection`,
   `realizationDefectIso`, `realizationDefectUnit`) with `meridionalGluing_residueBead`,
   proving the unit-factorization theorem
   `adj.unit.app X ≫ (realizationDefectIso adj X).hom =`
   `(λ_ X).inv ≫ (realizationDefectUnit adj ▷ X)`
   (so invertibility of the defect unit forces invertibility of `adj.unit` on every
   left-dualizable object) together with chain-map pushforward and closedness of the
   glued residue bead.
3. **Meridional subdivision, reflected-bend geometry, and two-wire bigon transport**:
   Packages `MeridionalSubdivision` (refinement of `uniform 0`, stationary transverse
   sewing, movie-stacking uniqueness, normal-framing uniqueness), `ReflectedMeridian`
   (angular straightening group law, oblique split-hoop opposite-sign crossings, bidegree
   shifts, and Fox 3-coloring obstruction), and `TwoWireTurnMovie` (ambient shear group
   law, collared RII tangency unfolding, and the bigon-removal vs. circuit-obstruction
   dichotomy).
4. **Split-meridian matrix trace contraction and reduced cyclic recut compatibility**:
   Combines `MeridianMatrixTrace` (upgraded to the universal chain contraction identity
   `∂ h x + h ∂ x = x - traceProj x` with idempotent `traceProj` and exactness on every
   nonzero-quantum cycle), `TraceSpecialization` (including `T = 0` specialization of
   `ResidueBead` and shuffle naturality), and `ReducedRecut` (functoriality, involution
   and conjugate naturality of `reducedRotate`, and complete cancellation of matched
   port potentials under `reducedCloseSeam` and two-sided planar stacking).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Annular.WireMeridionalRepresentationAssembly

open CategoryTheory MonoidalCategory TauCeti WithConv Matrix PowerSeries
open scoped TensorProduct unitInterval

/-! ## Section 1: Forward arc-group wire representation and uniqueness -/

section ForwardWire

variable (k H : Type) [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- A moving-core matrix family equipped with vanishing first rational cohomology,
yielding a unique constant-determinant forward representation into `ArcGroup.Jg k`
(Paper X l.4355–4374). -/
structure ForwardWireReconstruction where
  /-- The compatible finite-order matrix actions on the moving core. -/
  matrices : MovingCoreMatrices k H
  /-- Vanishing of the first rational cohomology of the reconstructed Hopf algebra. -/
  h1Vanishes : Subsingleton (ArcGroup.rationalCohomology k H 1)

namespace ForwardWireReconstruction

variable {k H} (R : ForwardWireReconstruction k H)

/-- The assembled `FiniteWireActions` extracted from the moving-core matrices. -/
def finiteActions : FiniteWireActions k H :=
  R.matrices.toFinite

/-- The canonical forward group-functor morphism to the constant-determinant arc group
`ArcGroup.Jg k` (Paper X l.4365–4374). -/
def forward : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ ArcGroup.Jg k :=
  R.finiteActions.forward R.h1Vanishes

/-- Every finite-order jet of `R.forward` recovers the corresponding moving-core action. -/
theorem forward_jet (s : ℕ) (A : CommAlgCat k) (x : WithConv (H →ₐ[k] A)) :
    GeneralLinearGroup.map (jet A (s + 1)).toRingHom ((R.forward.app A x).val) =
      R.matrices.action s A x :=
  R.matrices.forward_jet R.h1Vanishes s A x

/-- Existence and uniqueness of the forward arc-group representation matching all
finite-jet core specializations over every coefficient algebra (Paper X l.4365–4374). -/
theorem existsUnique_forward :
    ∃! f : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ ArcGroup.Jg k,
      ∀ (s : ℕ) (A : CommAlgCat k) (x : WithConv (H →ₐ[k] A)),
        GeneralLinearGroup.map (jet A (s + 1)).toRingHom (f.app A x).val =
          R.matrices.action s A x :=
  ⟨R.forward, fun s A x => R.forward_jet s A x,
    fun f hf => R.matrices.forward_unique R.h1Vanishes f hf⟩

/-- Vanishing first rational cohomology trivializes the universal determinant ratio. -/
theorem universalRatio_eq_one : R.finiteActions.universalRatio = 1 :=
  R.finiteActions.universalRatio_eq_one R.h1Vanishes

/-- Over every test algebra, the determinant of `R.forward` is constant in the wire
variable (Paper X l.4367–4374). -/
theorem forward_det_eq_const (A : CommAlgCat k) (x : WithConv (H →ₐ[k] A)) :
    ((GeneralLinearGroup.det (R.forward.app A x).val : A⟦X⟧ˣ) : A⟦X⟧) =
      PowerSeries.C (PowerSeries.constantCoeff
        ((GeneralLinearGroup.det (R.forward.app A x).val : A⟦X⟧ˣ) : A⟦X⟧)) := by
  obtain ⟨c, hc⟩ := ArcGroup.mem_constDetSubgroup.mp (R.forward.app A x).property
  have hdet : ((GeneralLinearGroup.det (R.forward.app A x).val : A⟦X⟧ˣ) : A⟦X⟧) =
      PowerSeries.C (c : A) := hc.symm
  rw [hdet, PowerSeries.constantCoeff_C]

/-- Every positive-degree wire coefficient of the determinant of `R.forward` vanishes. -/
theorem forward_det_coeff_pos_eq_zero (A : CommAlgCat k) (x : WithConv (H →ₐ[k] A))
    {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n
      ((GeneralLinearGroup.det (R.forward.app A x).val : A⟦X⟧ˣ) : A⟦X⟧) = 0 := by
  rw [R.forward_det_eq_const A x, PowerSeries.coeff_C, ite_eq_right hn]

/-- Each entry coefficient of `R.forward` is read directly from the top slot of the
corresponding finite-jet core matrix. -/
theorem forward_entry_coeff_eq_jet (A : CommAlgCat k) (x : WithConv (H →ₐ[k] A))
    (i j : Fin 2) (m : ℕ) :
    PowerSeries.coeff m ((R.forward.app A x).val.val i j) =
      ArcGroup.Unipotent.truncatedJetCoeffs A m ((R.matrices.action m A x).val i j)
        ⟨m, Nat.lt_succ_self m⟩ := by
  have h := congrArg (fun g => g.val i j) (R.forward_jet m A x)
  change jet A (m + 1) ((R.forward.app A x).val.val i j) = (R.matrices.action m A x).val i j at h
  rw [← h, MovingCoreMatrices.jet_coefficients]

/-- On translated finite-core generators `uⁿ eⱼ`, the matrix entries of `R.matrices`
recover the Toeplitz shifts of `R.forward` (Paper X l.4363–4367). -/
theorem forward_basis_entry (s : ℕ) (A : CommAlgCat k) (x : WithConv (H →ₐ[k] A))
    (i j : Fin 2) (m n : Fin (s + 1)) :
    ArcGroup.Unipotent.truncatedJetCoeffs A s
        ((R.matrices.action s A x).val i j * AdjoinRoot.root _ ^ n.val) m =
      if n.val ≤ m.val then
        PowerSeries.coeff (m.val - n.val) ((R.forward.app A x).val.val i j)
      else 0 :=
  R.matrices.forward_basis_entry R.h1Vanishes s A x i j m n

/-- Two test-algebra points have identical forward wire images if and only if all
finite-jet core actions agree on them. -/
theorem forward_eq_iff_actions_eq (A : CommAlgCat k) (x y : WithConv (H →ₐ[k] A)) :
    R.forward.app A x = R.forward.app A y ↔
      ∀ s : ℕ, R.matrices.action s A x = R.matrices.action s A y := by
  constructor
  · intro h s
    rw [← R.forward_jet s A x, ← R.forward_jet s A y, h]
  · intro h
    apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro m
    rw [R.forward_entry_coeff_eq_jet A x i j m, R.forward_entry_coeff_eq_jet A y i j m, h m]

/-- A test-algebra point lies in the kernel of `R.forward` if and only if every
finite-jet core action is trivial on it. -/
theorem forward_eq_one_iff_actions_eq_one (A : CommAlgCat k) (x : WithConv (H →ₐ[k] A)) :
    R.forward.app A x = 1 ↔ ∀ s : ℕ, R.matrices.action s A x = 1 := by
  have h1 : (R.forward.app A).hom 1 = 1 := map_one _
  constructor
  · intro hx s
    rw [← R.forward_jet s A x, hx]
    exact map_one _
  · intro h
    have hy : ∀ s : ℕ, R.matrices.action s A x = R.matrices.action s A 1 := fun s => by
      rw [h s, map_one]
    exact ((R.forward_eq_iff_actions_eq A x 1).mpr hy).trans h1

/-- Base change of coefficient algebras commutes simultaneously with `R.forward` and
with every finite-jet truncation. -/
theorem forward_natural_jet {A B : CommAlgCat k} (φ : A ⟶ B) (s : ℕ)
    (x : WithConv (H →ₐ[k] A)) :
    GeneralLinearGroup.map (jet B (s + 1)).toRingHom
        ((R.forward.app B (AlgHom.mapValue φ.hom x)).val) =
      GeneralLinearGroup.map
        (AdjoinRoot.mapAlgHom φ.hom (Polynomial.X ^ (s + 1)) (Polynomial.X ^ (s + 1))
          (by simp)).toRingHom
        (GeneralLinearGroup.map (jet A (s + 1)).toRingHom ((R.forward.app A x).val)) := by
  rw [R.forward_jet, R.forward_jet, R.matrices.baseChange s φ x]

end ForwardWireReconstruction

section HeartBridge

variable {k H}

private theorem jet_map_comm {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (s : ℕ) (v : A⟦X⟧) :
    jet B (s + 1) (PowerSeries.map φ.hom.toRingHom v) =
      AdjoinRoot.mapAlgHom φ.hom (Polynomial.X ^ (s + 1)) (Polynomial.X ^ (s + 1)) (by simp)
        (jet A (s + 1) v) := by
  apply (ArcGroup.Unipotent.truncatedJetCoeffs B s).injective
  rw [MovingCoreMatrices.jet_coefficients,
    ArcGroup.Unipotent.truncatedJetCoeffs_naturality A s φ.hom,
    MovingCoreMatrices.jet_coefficients]
  funext m
  simp [PowerSeries.coeff_map]

private theorem truncatedJetDropLast_jet (A : CommAlgCat.{0} k) (s : ℕ) (v : A⟦X⟧) :
    ArcGroup.Unipotent.truncatedJetDropLast A s (jet A (s + 2) v) = jet A (s + 1) v := by
  apply (ArcGroup.Unipotent.truncatedJetCoeffs A s).injective
  rw [ArcGroup.Unipotent.truncatedJetCoeffs_dropLast,
    MovingCoreMatrices.jet_coefficients, MovingCoreMatrices.jet_coefficients]
  rfl

/-- Extract the compatible `MovingCoreMatrices` directly from any morphism of group
functors into `ArcGroup.Jg k` by taking finite-order jets (Paper X l.4363–4374). -/
def movingCoreOfGroupHom
    (ν : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ ArcGroup.Jg k) :
    MovingCoreMatrices k H where
  action s A :=
    (GeneralLinearGroup.map (jet A (s + 1)).toRingHom).comp
      ((ArcGroup.constDetSubgroup A).subtype.comp (ν.app A).hom)
  baseChange s {A B} φ x := by
    have hnat : ν.app B (AlgHom.mapValue φ.hom x) = (ArcGroup.Jg k).map φ (ν.app A x) :=
      DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ν.naturality φ)) x
    apply Units.ext
    apply Matrix.ext
    intro i j
    change jet B (s + 1) ((ν.app B (AlgHom.mapValue φ.hom x)).val.val i j) =
      AdjoinRoot.mapAlgHom φ.hom (Polynomial.X ^ (s + 1)) (Polynomial.X ^ (s + 1)) (by simp)
        (jet A (s + 1) ((ν.app A x).val.val i j))
    rw [hnat]
    exact jet_map_comm φ s ((ν.app A x).val.val i j)
  reduction s A x := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact truncatedJetDropLast_jet A s ((ν.app A x).val.val i j)

/-- Under `H¹ = 0`, any group-functor morphism `ν : pointsFunctor H ⟶ ArcGroup.Jg k`
is uniquely reconstructed from its finite-jet core specializations. -/
theorem movingCoreOfGroupHom_forward_eq
    (ν : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ ArcGroup.Jg k)
    (h₁ : Subsingleton (ArcGroup.rationalCohomology k H 1)) :
    (movingCoreOfGroupHom ν).toFinite.forward h₁ = ν :=
  ((movingCoreOfGroupHom ν).forward_unique h₁ ν fun _ _ _ => rfl).symm

/-- Build a `ForwardWireReconstruction` from a `HeartReconstruction` whose reconstructed
group functor `W.Pi` is represented by `H` with `H¹(H) = 0` (Paper X l.4355–4374,
4915–4922). -/
def forwardWireOfHeart {C : DGCat k} {one positive : C.Obj}
    {HA : AugmentedHeart C one positive} (W : HeartReconstruction HA)
    (ρ : HopfAlgebra.pointsFunctor (R := k) (H := H) ≅ W.Pi)
    (h₁ : Subsingleton (ArcGroup.rationalCohomology k H 1)) :
    ForwardWireReconstruction k H where
  matrices := movingCoreOfGroupHom (ρ.hom ≫ W.nu.hom)
  h1Vanishes := h₁

/-- The forward wire assembled from a representable `HeartReconstruction` recovers the
heart comparison isomorphism `ρ.hom ≫ W.nu.hom`. -/
theorem forwardWireOfHeart_forward_eq {C : DGCat k} {one positive : C.Obj}
    {HA : AugmentedHeart C one positive} (W : HeartReconstruction HA)
    (ρ : HopfAlgebra.pointsFunctor (R := k) (H := H) ≅ W.Pi)
    (h₁ : Subsingleton (ArcGroup.rationalCohomology k H 1)) :
    (forwardWireOfHeart W ρ h₁).forward = ρ.hom ≫ W.nu.hom :=
  movingCoreOfGroupHom_forward_eq (ρ.hom ≫ W.nu.hom) h₁

/-- The fiber action of `HeartReconstruction` on `W.wire s` agrees entry-for-entry with
the translated-generator jet action of `forwardWireOfHeart` (Paper X l.4363–4367). -/
theorem forwardWireOfHeart_basis_entry {C : DGCat k} {one positive : C.Obj}
    {HA : AugmentedHeart C one positive} (W : HeartReconstruction HA)
    (ρ : HopfAlgebra.pointsFunctor (R := k) (H := H) ≅ W.Pi)
    (h₁ : Subsingleton (ArcGroup.rationalCohomology k H 1))
    (A : CommAlgCat k) (x : WithConv (H →ₐ[k] A)) (s : ℕ)
    (i j : Fin 2) (m n : Fin (s + 1)) :
    ((W.wireBasis s).baseChange A).repr
        (HA.actOn A (W.act A (ρ.hom.app A x)) (W.wire s)
          (((W.wireBasis s).baseChange A) (j, n))) (i, m) =
      ArcGroup.Unipotent.truncatedJetCoeffs A s
        (((forwardWireOfHeart W ρ h₁).matrices.action s A x).val i j *
          AdjoinRoot.root _ ^ n.val) m := by
  rw [W.nu_eval A (ρ.hom.app A x) s i j m n,
    (forwardWireOfHeart W ρ h₁).forward_basis_entry s A x i j m n,
    forwardWireOfHeart_forward_eq W ρ h₁]
  rfl

/-- The forward wire built from a representable `HeartReconstruction` automatically
detects the weight-one upper wire jet over `DualNumber k` (Paper X l.4355–4470). -/
theorem forwardWireOfHeart_detectsWireJet {C : DGCat k} {one positive : C.Obj}
    {HA : AugmentedHeart C one positive} (W : HeartReconstruction HA)
    (ρ : HopfAlgebra.pointsFunctor (R := k) (H := H) ≅ W.Pi)
    (h₁ : Subsingleton (ArcGroup.rationalCohomology k H 1)) :
    DetectsWireJet (forwardWireOfHeart W ρ h₁).forward := by
  refine ⟨ρ.inv.app (wireDual k) W.upperJet, ?_, ?_⟩
  · have hnat :
        (HopfAlgebra.pointsFunctor (R := k) (H := H)).map (wireResidue k)
          (ρ.inv.app (wireDual k) W.upperJet) =
        ρ.inv.app (CommAlgCat.of k k) (W.Pi.map (wireResidue k) W.upperJet) :=
      DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ρ.inv.naturality (wireResidue k)).symm)
        W.upperJet
    rw [hnat, W.upperJet_reduce, map_one]
  · rw [forwardWireOfHeart_forward_eq W ρ h₁]
    change W.nu.hom.app (wireDual k)
      (ρ.hom.app (wireDual k) (ρ.inv.app (wireDual k) W.upperJet)) = upperWireJet k
    have hinv :
        ρ.hom.app (wireDual k) (ρ.inv.app (wireDual k) W.upperJet) = W.upperJet :=
      DFunLike.congr_fun (congrArg GrpCat.Hom.hom (ρ.inv_hom_id_app (wireDual k))) W.upperJet
    rw [hinv, W.upperJet_read]

end HeartBridge

section MovingWireSpecialization

variable {k : Type} [Field k] {C : DGCat k} {one positive : C.Obj}
  {HA : AugmentedHeart C one positive} (W : HeartReconstruction HA)
  {A : Type} [Category A]
  {extend : C.DerivedRightModules ⥤ A} {forget : A ⥤ C.DerivedRightModules}
  {reduce : A ⥤ C.DerivedRightModules} {inflate : C.DerivedRightModules ⥤ A}

/-- Combining the dual-number free-fiber criterion (`eq_toCore_of_freeFiber`) with the
scalar adjunction (`specialize_of_residueUnit`): whenever the restricted residue target
factors through `freeFiberResidue` via a marked dual-number placement, specialization of
any arrow out of the constant wire is postcomposition with `W.toCore`
(Paper X l.4358–4366, 4392–4398, 4433–4436). -/
theorem specialize_eq_postcompose_of_freeFiber
    (free : extend ⊣ forget) (residue : reduce ⊣ inflate)
    (constant : inflate ⋙ forget ≅ 𝟭 C.DerivedRightModules)
    {V : C.DerivedRightModules} {U : A}
    (source : reduce.obj (extend.obj V) ≅ V)
    (target : reduce.obj U ≅ C.derivedRepresentable positive)
    (moving : HA.inclusion.obj (W.wire 1) ≅ forget.obj U)
    (sourceMark : free.homEquiv V _ (residue.homEquiv _ V source.hom) = (constant.app V).inv)
    (placed : HA.fiber.obj (W.wire 1) →ₗ[k] DualNumber k ⊗[k] HA.fiber.obj HA.core)
    (marked : ∀ (j : Fin 2) (n : Fin 2),
      placed (W.wireBasis 1 (j, n)) =
        (if n = 0 then 1 else TrivSqZeroExt.inr (1 : k)) ⊗ₜ[k]
          HA.fiber.map W.residueIso.hom (W.wireBasis 0 (j, 0)))
    (specialize :
      (HA.fiber.map (W.readTarget moving
        (forget.map (residue.unit.app U ≫ inflate.map target.hom) ≫
          (constant.app _).hom))).hom =
        HeartReconstruction.freeFiberResidue (H := HA) ∘ₗ placed)
    (f : extend.obj V ⟶ U) :
    source.inv ≫ reduce.map f ≫ target.hom =
      free.homEquiv V U f ≫ moving.inv ≫ HA.inclusion.map W.toCore ≫ HA.coreIso.hom := by
  rw [HeartReconstruction.specialize_of_residueUnit free residue constant source target
    sourceMark f]
  have hcore :
      W.readTarget moving
        (forget.map (residue.unit.app U ≫ inflate.map target.hom) ≫ (constant.app _).hom) =
      W.toCore :=
    W.eq_toCore_of_freeFiber _ placed marked specialize
  rw [← hcore, HeartReconstruction.readTarget, HA.inclusionFullyFaithful.map_preimage]
  simp

end MovingWireSpecialization

end ForwardWire

/-! ## Section 2: Monoidal realization projection and defect-residue adjunction package -/

section RealizationDefect

universe v w u u'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{w} D]
  [MonoidalCategory C] [MonoidalCategory D]

/-- Strong monoidal realization preserves the existence of left duals by transporting
exact pairings (Paper X l.4328–4332). -/
@[instance_reducible]
def imageHasLeftDual (L : C ⥤ D) [L.Monoidal] (X : C) [HasLeftDual X] :
    HasLeftDual (L.obj X) where
  leftDual := L.obj (ᘁX)
  exact := imageExactPairing L (ᘁX) X

variable {L : C ⥤ D} [L.Monoidal] {R : D ⥤ C} (adj : L ⊣ R)

/-- Explicit naturality of the projection isomorphism `realizationProjection adj X` in
the target-category factor (Paper X l.4330–4332). -/
theorem realizationProjection_naturality (X : C) [HasLeftDual X] {Y Y' : D} (g : Y ⟶ Y') :
    R.map (g ▷ L.obj X) ≫ (realizationProjection adj X).hom.app Y' =
      (realizationProjection adj X).hom.app Y ≫ (R.map g ▷ X) :=
  (realizationProjection adj X).hom.naturality g

private theorem tensorRightAdjunction_homEquiv_eval {M : Type*} [Category M]
    [MonoidalCategory M] (A B : M) [ExactPairing A B] :
    (tensorRightAdjunction A B).homEquiv B (𝟙_ M) (ε_ A B) = (λ_ B).inv := by
  rw [tensorRightAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change (ρ_ B).inv ≫ B ◁ η_ A B ≫ (α_ B A B).inv ≫ ε_ A B ▷ B = (λ_ B).inv
  rw [ExactPairing.coevaluation_evaluation, Iso.inv_hom_id_assoc]

/-- The fundamental defect-unit factorization theorem (Paper X l.3890–3896, 4330–4332):
for every left-dualizable object `X`, composing the adjunction unit `X ⟶ R (L X)` with
`realizationDefectIso adj X : R (L X) ≅ R (𝟙_ D) ⊗ X` equals tensoring `X` on the left
with `realizationDefectUnit adj : 𝟙_ C ⟶ R (𝟙_ D)`. -/
theorem realizationDefectIso_unit (X : C) [HasLeftDual X] :
    adj.unit.app X ≫ (realizationDefectIso adj X).hom =
      (λ_ X).inv ≫ (realizationDefectUnit adj ▷ X) := by
  let : ExactPairing (L.obj (ᘁX)) (L.obj X) := imageExactPairing L (ᘁX) X
  let adj₁ :=
    (adj.comp (tensorRightAdjunction (L.obj (ᘁX)) (L.obj X))).ofNatIsoLeft
      (Functor.Monoidal.commTensorRight L (ᘁX))
  let adj₂ := (tensorRightAdjunction (ᘁX) X).comp adj
  let g : (tensorRight (ᘁX) ⋙ L).obj X ⟶ 𝟙_ D :=
    L.map (ε_ (ᘁX) X) ≫ Functor.OplaxMonoidal.η L
  have htransport :
      adj₁.homEquiv X (𝟙_ D) g ≫ (Adjunction.rightAdjointUniq adj₁ adj₂).hom.app (𝟙_ D) =
        adj₂.homEquiv X (𝟙_ D) g := by
    simp only [Adjunction.homEquiv_unit, Category.assoc,
      (Adjunction.rightAdjointUniq adj₁ adj₂).hom.naturality,
      Adjunction.unit_rightAdjointUniq_hom_app_assoc]
  have hlhs :
      adj₁.homEquiv X (𝟙_ D) g = adj.unit.app X ≫ R.map (λ_ (L.obj X)).inv := by
    dsimp only [adj₁]
    rw [Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv]
    change adj.homEquiv X (𝟙_ D ⊗ L.obj X)
      ((tensorRightAdjunction (L.obj (ᘁX)) (L.obj X)).homEquiv (L.obj X) (𝟙_ D)
        (ε_ (L.obj (ᘁX)) (L.obj X))) = _
    rw [tensorRightAdjunction_homEquiv_eval, Adjunction.homEquiv_unit]
  have hrhs :
      adj₂.homEquiv X (𝟙_ D) g = (λ_ X).inv ≫ (realizationDefectUnit adj ▷ X) := by
    rw [show adj₂.homEquiv X (𝟙_ D) g =
      (tensorRightAdjunction (ᘁX) X).homEquiv X (R.obj (𝟙_ D))
        (adj.homEquiv (X ⊗ ᘁX) (𝟙_ D) g) from by
      simp [adj₂, Adjunction.comp_homEquiv]]
    have hadj : adj.homEquiv (X ⊗ ᘁX) (𝟙_ D) g = ε_ (ᘁX) X ≫ realizationDefectUnit adj := by
      dsimp only [g]
      rw [adj.homEquiv_naturality_left]
      rfl
    rw [hadj, (tensorRightAdjunction (ᘁX) X).homEquiv_naturality_right,
      tensorRightAdjunction_homEquiv_eval]
    rfl
  change adj.unit.app X ≫ R.map (λ_ (L.obj X)).inv ≫
      (Adjunction.rightAdjointUniq adj₁ adj₂).hom.app (𝟙_ D) = _
  rw [← Category.assoc, ← hlhs, htransport, hrhs]

/-- Explicit reconstruction of the adjunction unit on a dualizable object from the
defect unit and `realizationDefectIso` (Paper X l.3894–3896). -/
theorem unit_eq_defectUnit_comp_inv (X : C) [HasLeftDual X] :
    adj.unit.app X =
      (λ_ X).inv ≫ (realizationDefectUnit adj ▷ X) ≫ (realizationDefectIso adj X).inv := by
  rw [← Category.assoc, ← realizationDefectIso_unit adj X, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Whenever the defect unit `𝟙_ C ⟶ R (𝟙_ D)` is an isomorphism, the realization
adjunction unit `X ⟶ R (L X)` is an isomorphism for every left-dualizable object `X`
(Paper X l.3894–3896, 4330–4332). -/
theorem isIso_unit_of_isIso_defectUnit [IsIso (realizationDefectUnit adj)]
    (X : C) [HasLeftDual X] : IsIso (adj.unit.app X) := by
  rw [unit_eq_defectUnit_comp_inv adj X]
  infer_instance

/-- Bundled strong monoidal realization adjunction with its projection formula, defect
object, defect unit, and unit-factorization interface (Paper X l.3890–3896, 4330–4332). -/
structure RealizationDefectPackage (C : Type u) (D : Type u')
    [Category.{v} C] [Category.{w} D] [MonoidalCategory C] [MonoidalCategory D] where
  /-- The strong monoidal realization functor. -/
  realize : C ⥤ D
  /-- The strong monoidal structure on `realize`. -/
  [realizeMonoidal : realize.Monoidal]
  /-- The right adjoint functor. -/
  rightAdjoint : D ⥤ C
  /-- The realization adjunction. -/
  adjunction : realize ⊣ rightAdjoint

attribute [instance] RealizationDefectPackage.realizeMonoidal

namespace RealizationDefectPackage

variable (P : RealizationDefectPackage C D)

/-- The defect object `R (𝟙_ D)` in `C`. -/
def defectObj : C :=
  P.rightAdjoint.obj (𝟙_ D)

/-- The defect unit `𝟙_ C ⟶ R (𝟙_ D)`. -/
def defectUnit : 𝟙_ C ⟶ P.defectObj :=
  realizationDefectUnit P.adjunction

/-- The natural projection isomorphism for any left-dualizable object `X`. -/
def projection (X : C) [HasLeftDual X] :
    tensorRight (P.realize.obj X) ⋙ P.rightAdjoint ≅ P.rightAdjoint ⋙ tensorRight X :=
  realizationProjection P.adjunction X

/-- The defect-factorization isomorphism `R (L X) ≅ defectObj ⊗ X`. -/
def defectIso (X : C) [HasLeftDual X] :
    P.rightAdjoint.obj (P.realize.obj X) ≅ P.defectObj ⊗ X :=
  realizationDefectIso P.adjunction X

/-- The unit-factorization identity inside `RealizationDefectPackage`. -/
theorem unit_factorization (X : C) [HasLeftDual X] :
    P.adjunction.unit.app X ≫ (P.defectIso X).hom =
      (λ_ X).inv ≫ (P.defectUnit ▷ X) :=
  realizationDefectIso_unit P.adjunction X

/-- Invertibility of `P.defectUnit` forces `P.adjunction.unit.app X` to be an
isomorphism for every left-dualizable object `X`. -/
theorem unit_isIso_of_defectUnit_isIso [h : IsIso P.defectUnit] (X : C) [HasLeftDual X] :
    IsIso (P.adjunction.unit.app X) := by
  have : IsIso (realizationDefectUnit P.adjunction) := h
  exact isIso_unit_of_isIso_defectUnit P.adjunction X

end RealizationDefectPackage

section ResidueBeadTransport

variable {k : Type} [CommRing k] (A : Strict.DGBicat k) {p q : A.Conf} {S Q : (A.Cat p q).Obj}

/-- Pushing `meridionalGluing_residueBead` along any chain map out of the identity-band
trace Hom preserves the exact boundary witnessing homology between the glued residue bead
and the straight identity insertion (Paper X l.4430–4433, Paper F l.263–266). -/
theorem meridionalGluing_residueBead_push (B : Strict.Trace.ResidueBead S Q)
    {E : GComplex k}
    (Φ : GComplex.Hom
      (Strict.DGBicat.traceHom A.tautologicalBimodule (A.identityClosure p) (A.identityClosure q))
      E) :
    E.d (Φ.f ((A.meridionalGluing.map p q).f
        (Strict.Trace.normalize (Strict.Bimodule.diagonal (A.Cat p q)) B.rawPrimitive))) =
      Φ.f ((A.meridionalGluing.map p q).f
          (Strict.Trace.normalize (Strict.Bimodule.diagonal (A.Cat p q)) B.rawCycle)) -
        Φ.f (Strict.Trace.insertZero (A.identityCoefficient p q) S
          (((A.diagonalToIdentityCoefficient p q).app S S).f ((A.Cat p q).id S))) := by
  rw [← Φ.comm_apply, A.meridionalGluing_residueBead B, map_sub]

/-- When a chain map `Φ` sends the marked straight insertion to the target core identity
`E.id v`, the pushed glued bead cycle differs from `E.id v` by an explicit boundary
(Paper F l.264–265, Paper X l.4430–4435). -/
theorem meridionalGluing_residueBead_core_boundary (B : Strict.Trace.ResidueBead S Q)
    {E : DGCat k} {v : E.Obj}
    (Φ : GComplex.Hom
      (Strict.DGBicat.traceHom A.tautologicalBimodule (A.identityClosure p) (A.identityClosure q))
      (E.Hom v v))
    (mark : Φ.f (Strict.Trace.insertZero (A.identityCoefficient p q) S
        (((A.diagonalToIdentityCoefficient p q).app S S).f ((A.Cat p q).id S))) = E.id v) :
    (E.Hom v v).d (Φ.f ((A.meridionalGluing.map p q).f
        (Strict.Trace.normalize (Strict.Bimodule.diagonal (A.Cat p q)) B.rawPrimitive))) =
      Φ.f ((A.meridionalGluing.map p q).f
        (Strict.Trace.normalize (Strict.Bimodule.diagonal (A.Cat p q)) B.rawCycle)) - E.id v := by
  rw [meridionalGluing_residueBead_push A B Φ, mark]

/-- Pulling `meridionalGluing_residueBead` back along the strict cut inverse
`A.identityTraceMap p q` recovers the diagonal trace boundary of `B.rawPrimitive`. -/
theorem meridionalGluing_residueBead_cut_inverse (B : Strict.Trace.ResidueBead S Q) :
    (Strict.Trace.complex (Strict.Bimodule.diagonal (A.Cat p q))).d
        (Strict.Trace.normalize (Strict.Bimodule.diagonal (A.Cat p q)) B.rawPrimitive) =
      Strict.Trace.normalize (Strict.Bimodule.diagonal (A.Cat p q)) B.rawCycle -
        Strict.Trace.insertZero (Strict.Bimodule.diagonal (A.Cat p q)) S ((A.Cat p q).id S) := by
  have h := meridionalGluing_residueBead_push A B (A.identityTraceMap p q)
  erw [A.cut_glue_apply p q, A.cut_glue_apply p q, A.identityTraceMap_insert_id p q S] at h
  exact h

/-- The glued residue bead cycle is closed in the strict identity-band trace Hom
complex (Paper X l.4430–4433). -/
theorem meridionalGluing_residueBead_cycle_closed (B : Strict.Trace.ResidueBead S Q) :
    (Strict.DGBicat.traceHom A.tautologicalBimodule
        (A.identityClosure p) (A.identityClosure q)).d
      ((A.meridionalGluing.map p q).f
        (Strict.Trace.normalize (Strict.Bimodule.diagonal (A.Cat p q)) B.rawCycle)) = 0 := by
  set T := Strict.DGBicat.traceHom A.tautologicalBimodule
    (A.identityClosure p) (A.identityClosure q)
  have hbd := A.meridionalGluing_residueBead B
  have hdd : T.d (T.d ((A.meridionalGluing.map p q).f
      (Strict.Trace.normalize (Strict.Bimodule.diagonal (A.Cat p q)) B.rawPrimitive))) = 0 :=
    LinearMap.congr_fun T.d_sq _
  rw [hbd, map_sub] at hdd
  have hid :
      T.d (Strict.Trace.insertZero (A.identityCoefficient p q) S
        (((A.diagonalToIdentityCoefficient p q).app S S).f ((A.Cat p q).id S))) = 0 := by
    rw [← A.meridionalGluing_insert_id p q S]
    have hcomm :
        T.d ((A.meridionalGluing.map p q).f
          (Strict.Trace.insertZero (Strict.Bimodule.diagonal (A.Cat p q)) S
            ((A.Cat p q).id S))) =
        (A.meridionalGluing.map p q).f
          ((Strict.Trace.complex (Strict.Bimodule.diagonal (A.Cat p q))).d
            (Strict.Trace.insertZero (Strict.Bimodule.diagonal (A.Cat p q)) S
              ((A.Cat p q).id S))) :=
      ((A.meridionalGluing.map p q).comm_apply _).symm
    have hdiag :
        (Strict.Trace.complex (Strict.Bimodule.diagonal (A.Cat p q))).d
          (Strict.Trace.insertZero (Strict.Bimodule.diagonal (A.Cat p q)) S
            ((A.Cat p q).id S)) = 0 := by
      rw [Strict.Trace.complex_d_insertZero]
      change Strict.Trace.insertZero (Strict.Bimodule.diagonal (A.Cat p q)) S
        (((A.Cat p q).Hom S S).d ((A.Cat p q).id S)) = 0
      rw [(A.Cat p q).id_closed, map_zero]
    rw [hcomm, hdiag, map_zero]
  rw [hid, sub_zero] at hdd
  exact hdd

/-- Combined package pairing a `RealizationDefectPackage` with a strict meridional
`ResidueBead` boundary relation in a `DGBicat` (Paper X l.3890–3896, 4330–4332,
4430–4435). -/
structure MeridionalDefectResidueAssembly (C : Type u) (D : Type u')
    [Category.{v} C] [Category.{w} D] [MonoidalCategory C] [MonoidalCategory D]
    {k : Type} [CommRing k] (A : Strict.DGBicat k) (p q : A.Conf)
    (S Q : (A.Cat p q).Obj) where
  /-- The strong monoidal realization adjunction and its defect object. -/
  realization : RealizationDefectPackage C D
  /-- The residue bead connecting the moving wire to the straight identity cut. -/
  bead : Strict.Trace.ResidueBead S Q

/-- Summary theorem for `MeridionalDefectResidueAssembly`: every left-dualizable object
satisfies the defect-unit factorization, and the glued bead cycle is homologous to the
marked straight identity insertion. -/
theorem MeridionalDefectResidueAssembly.summary
    {k : Type} [CommRing k] {A : Strict.DGBicat k} {p q : A.Conf}
    {S Q : (A.Cat p q).Obj}
    (M : MeridionalDefectResidueAssembly C D A p q S Q) :
    (∀ (X : C) [HasLeftDual X],
      M.realization.adjunction.unit.app X ≫ (M.realization.defectIso X).hom =
        (λ_ X).inv ≫ (M.realization.defectUnit ▷ X)) ∧
    ((Strict.DGBicat.traceHom A.tautologicalBimodule
        (A.identityClosure p) (A.identityClosure q)).d
      ((A.meridionalGluing.map p q).f
        (Strict.Trace.normalize (Strict.Bimodule.diagonal (A.Cat p q)) M.bead.rawPrimitive)) =
      (show Strict.Trace.Chains (A.identityCoefficient p q) from
        (A.meridionalGluing.map p q).f
          (Strict.Trace.normalize (Strict.Bimodule.diagonal (A.Cat p q)) M.bead.rawCycle)) -
        Strict.Trace.insertZero (A.identityCoefficient p q) S
          (((A.diagonalToIdentityCoefficient p q).app S S).f ((A.Cat p q).id S))) :=
  ⟨fun X _ => M.realization.unit_factorization X, A.meridionalGluing_residueBead M.bead⟩

end ResidueBeadTransport

end RealizationDefect

/-! ## Section 3: Meridional subdivision, reflected-bend geometry, and two-wire bigon transport -/

section GeometryAssembly

section SubdivisionAssembly

open MeridionalCut

/-- Every longitudinal subdivision refines the trivial zero-interior-cut subdivision
`Subdivision.uniform 0`. -/
theorem subdivision_refines_uniform_zero {n : ℕ} (S : Subdivision n) (i : Fin (n + 1)) :
    S.interval i ⊆ (Subdivision.uniform 0).interval 0 := by
  intro t _
  have h0 : (Subdivision.uniform 0).mark (0 : Fin 1).castSucc = 0 :=
    (Subdivision.uniform 0).first
  have h1 : (Subdivision.uniform 0).mark (0 : Fin 1).succ = 1 :=
    (Subdivision.uniform 0).last
  exact ⟨h0.symm ▸ bot_le, h1.symm ▸ le_top⟩

/-- Sewing a stationary (longitude-independent) transverse field `φ : C(X, Y)` across
any subdivision uniquely yields the constant-in-longitude global field
`φ.comp ContinuousMap.snd` (Paper F l.263–266, 574–576). -/
theorem existsUnique_sew_stationary {n : ℕ} (S : Subdivision n)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X]
    (φ : C(X, Y)) :
    ∃! g : C(Circle × X, Y),
      (∀ i, g.comp (S.chart i) = φ.comp ContinuousMap.snd) ∧
      g = φ.comp ContinuousMap.snd := by
  refine ⟨φ.comp ContinuousMap.snd, ⟨fun _ => ContinuousMap.ext fun _ => rfl, rfl⟩, ?_⟩
  rintro g ⟨hg, _⟩
  have hunique := S.existsUnique_sew (fun _ => φ.comp ContinuousMap.snd) (fun _ x => φ x)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) rfl
  exact hunique.unique hg (fun _ => ContinuousMap.ext fun _ => rfl)

/-- Transverse reparametrization commutes with restriction to every slab chart of a
subdivision (Paper X l.1742–1756). -/
theorem sew_comp_prodMap {n : ℕ} (S : Subdivision n)
    {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
    (g : C(Circle × Y, X')) (h : C(X, Y)) (i : Fin (n + 1)) :
    (g.comp (ContinuousMap.id Circle |>.prodMap h)).comp (S.chart i) =
      (g.comp (S.chart i)).comp (ContinuousMap.id (S.interval i) |>.prodMap h) :=
  ContinuousMap.ext fun p => congrArg g (S.chart_place i p h).symm

/-- Concatenating two global movies sewn from compatible slab movies yields the unique
global movie sewing the slabwise concatenations (Paper F l.263–266, Paper X l.1752–1760). -/
theorem existsUnique_sew_movies_trans {n : ℕ} (S : Subdivision n)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ f₂ : C(Circle × X, Y)}
    (H₁ : f₀.Homotopy f₁) (H₂ : f₁.Homotopy f₂)
    (F₁ : ∀ i, (f₀.comp (S.chart i)).Homotopy (f₁.comp (S.chart i)))
    (F₂ : ∀ i, (f₁.comp (S.chart i)).Homotopy (f₂.comp (S.chart i)))
    (h₁ : ∀ i, H₁.compContinuousMap (S.chart i) = F₁ i)
    (h₂ : ∀ i, H₂.compContinuousMap (S.chart i) = F₂ i) :
    ∃! H : f₀.Homotopy f₂,
      ∀ i, H.compContinuousMap (S.chart i) = (F₁ i).trans (F₂ i) := by
  refine ⟨H₁.trans H₂, fun i => by rw [S.stack_movies H₁ H₂ i, h₁ i, h₂ i], fun H' h' => ?_⟩
  exact ContinuousMap.Homotopy.ext fun t =>
    congrFun (S.ext_on_charts (f := fun p => H' (t.1, p))
      (g := fun p => (H₁.trans H₂) (t.1, p)) fun i p => by
        have hL := DFunLike.congr_fun (h' i) (t.1, p)
        have hR := DFunLike.congr_fun (by rw [S.stack_movies H₁ H₂ i, h₁ i, h₂ i] :
          (H₁.trans H₂).compContinuousMap (S.chart i) = (F₁ i).trans (F₂ i)) (t.1, p)
        exact hL.trans hR.symm) t.2

/-- Over any longitudinal subdivision, both the positive core normal framing and the
oppositely oriented two-core cylinder framing are uniquely determined by their slab
restrictions (Paper F l.574–576, Paper X l.1748–1760). -/
theorem subdivision_core_normals_unique {n : ℕ} (S : Subdivision n) (p q : Disk) :
    (∀ w, Subdivision.positiveNormal p w = 0 ↔ w ∈ Set.range (sewArc (coreInterval p true))) ∧
    (∀ N : I × SolidTorus → E2,
      (∀ i t (s : S.interval i) z,
        N (t, S.chart i (s, z)) = Movie.normalComplex.symm ((z : ℂ) - p)) →
      N = fun w => Subdivision.positiveNormal p w.2) ∧
    (∀ N : I × SolidTorus → E2,
      (∀ i t (s : S.interval i) z,
        N (t, S.chart i (s, z)) = Movie.normalComplex.symm (pairEquation p q z)) →
      N = (coreCylinder p q).f) :=
  ⟨Subdivision.positiveNormal_zero p, S.positiveNormal_unique p, S.coreCylinder_unique p q⟩

end SubdivisionAssembly

section ReflectedBendAssembly

/-- The angular straightening slide is the identity at time zero. -/
theorem slide_zero (a : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    ReflectedMeridian.slide a 0 p = p := by
  simp [ReflectedMeridian.slide]

/-- The angular straightening slides form an additive one-parameter group action. -/
theorem slide_add (a : ℝ × ℝ → ℝ) (s t : ℝ) (p : ℝ × ℝ × ℝ) :
    ReflectedMeridian.slide a s (ReflectedMeridian.slide a t p) =
      ReflectedMeridian.slide a (s + t) p :=
  Prod.ext (by dsimp [ReflectedMeridian.slide]; ring) rfl

/-- At `t = 1` the slide completely straightens every angular pushoff ribbon of the bent
meridional disk (Paper X l.4696–4698). -/
theorem slide_straighten_ribbon (a : ℝ × ℝ → ℝ) (u : ℝ) (p : ℝ × ℝ) :
    ReflectedMeridian.slide a 1 (a p + u, p) = (u, p) := by
  simpa using ReflectedMeridian.slide_ribbon a 1 u p

/-- Composing two ambient slide equivalences adds their time parameters. -/
theorem slideEquiv_trans (a : ℝ × ℝ → ℝ) (s t : ℝ) :
    (ReflectedMeridian.slideEquiv a t).trans (ReflectedMeridian.slideEquiv a s) =
      ReflectedMeridian.slideEquiv a (s + t) := by
  ext p
  · simp [ReflectedMeridian.slideEquiv, ReflectedMeridian.slide]; ring
  · rfl
  · rfl

/-- Complete oblique split-hoop crossing geometry for positive tilt `ε > 0` and an
exterior wire height `c` outside `[-1, 1]` (Paper F l.3757–3766, Paper X l.4685–4698):
injectivity on the disk, exactly two distinct projected crossings at `(0, ±1)` with
distinct angular coordinates, strict height separation from the whole disk, framing
rotation into the viewing kernel, and opposite unit crossing determinants. -/
theorem splitHoop_crossing_geometry {ε c : ℝ} (hε : 0 < ε) (hc : 1 < c ∨ c < -1) :
    Function.Injective (fun p : ℝ × ℝ => ReflectedMeridian.diagram ε (0, p)) ∧
    (ε * (1 - c) ≠ ε * (-1 - c)) ∧
    (∀ s x z : ℝ, x ^ 2 + z ^ 2 = 1 →
      (ReflectedMeridian.diagram ε (0, x, z) = ReflectedMeridian.diagram ε (s, 0, c) ↔
        x = 0 ∧ ((z = 1 ∧ s = ε * (1 - c)) ∨ (z = -1 ∧ s = ε * (-1 - c))))) ∧
    (∀ x z : ℝ, x ^ 2 + z ^ 2 ≤ 1 → z ≠ c) ∧
    (ReflectedMeridian.crossingDet ε 0 1 = -1 ∧
      ReflectedMeridian.crossingDet ε 0 (-1) = 1 ∧
      ReflectedMeridian.crossingDet ε 0 1 * ReflectedMeridian.crossingDet ε 0 (-1) = -1) := by
  refine ⟨ReflectedMeridian.diskDiagram_injective hε.ne', ?_,
    fun s x z h => ReflectedMeridian.wire_meets_hoop_iff ε c s x z h,
    fun x z hd => ?_, ?_⟩
  · intro heq
    have hdiff : ε * 2 = 0 := by linarith
    have : (0 : ℝ) < ε * 2 := by positivity
    linarith
  · rcases hc with hgt | hlt
    · exact ((ReflectedMeridian.wire_outside_disk hd).1 hgt).ne
    · exact ((ReflectedMeridian.wire_outside_disk hd).2 hlt).ne'
  · obtain ⟨h1, h2⟩ := ReflectedMeridian.opposite_crossings ε
    exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Summary of the reflected-meridian bidegree shifts, internal torus readings, `E`-twist
gradings, and red longitude homology correction (Paper X l.4477–4482, 4584–4597,
4696–4702, 4734–4737). -/
theorem reflectedMeridian_shifts_and_readings :
    (ReflectedMeridian.doubledClosedShift false = (0, 0) ∧
      ReflectedMeridian.doubledClosedShift true = (0, 4)) ∧
    (ReflectedMeridian.torusInternalReading true 1 1 0 = (1, 0) ∧
      ReflectedMeridian.torusInternalReading true 1 (-1) 0 = (-1, 0) ∧
      ReflectedMeridian.torusInternalReading true 2 0 0 = (0, 0) ∧
      ReflectedMeridian.torusInternalReading false 1 (-1) (-2) = (1, 0) ∧
      ReflectedMeridian.torusInternalReading false 1 1 0 = (-1, 0) ∧
      ReflectedMeridian.torusInternalReading false 2 0 (-2) = (0, 0)) ∧
    (∀ n r : ℤ, (n = 1 ∨ n = -1) →
      (n + 2 * r = 1 ↔ (n = 1 ∧ r = 0) ∨ (n = -1 ∧ r = 1))) :=
  ⟨ReflectedMeridian.doubledClosedShift_values,
    ReflectedMeridian.placement_table_readings,
    fun _ _ h => ReflectedMeridian.red_longitude h⟩

/-- Fox 3-coloring obstruction separating the local trefoil closure (`σ₁³`) from the
unknot, together with local Reidemeister I–III invariance (Paper X l.4696–4698). -/
theorem trefoil_fox3_obstruction :
    (∃ f : Fin 3 → ZMod 3, ReflectedMeridian.IsTrefoil3Coloring f ∧ f 0 ≠ f 1) ∧
    Nat.card { f : Fin 3 → ZMod 3 // ReflectedMeridian.IsTrefoil3Coloring f } ≠
      Nat.card (ZMod 3) ∧
    (∀ a b : ZMod 3, ReflectedMeridian.fox3Rel a a b ↔ b = a) ∧
    (∀ a b c : ZMod 3,
      (∃! m : ZMod 3, ReflectedMeridian.fox3Rel a b m ∧ ReflectedMeridian.fox3Rel m b c) ↔
        c = a) ∧
    (∀ t m m' b b' : ZMod 3,
      (∃! v : ZMod 3, ReflectedMeridian.fox3Rel m t m' ∧ ReflectedMeridian.fox3Rel b t v ∧
        ReflectedMeridian.fox3Rel v m' b') ↔
      (∃! u : ZMod 3, ReflectedMeridian.fox3Rel b m u ∧ ReflectedMeridian.fox3Rel m t m' ∧
        ReflectedMeridian.fox3Rel u t b')) := by
  obtain ⟨h9, h3⟩ := ReflectedMeridian.trefoil_3coloring_card
  exact ⟨ReflectedMeridian.trefoil_has_nontrivial_3coloring,
    by rw [h9, h3]; norm_num,
    ReflectedMeridian.fox3_reidemeister1,
    ReflectedMeridian.fox3_reidemeister2,
    ReflectedMeridian.fox3_reidemeister3⟩

end ReflectedBendAssembly

section TwoWireBigonAssembly

/-- The ambient shear transport of `TwoWireTurnMovie` is the identity at zero depth. -/
theorem transport_zero : TwoWireTurnMovie.transport 0 = Homeomorph.refl (ℝ × ℝ) := by
  ext w <;> simp [TwoWireTurnMovie.transport, TwoWireTurnMovie.shear]

/-- Composing two ambient shear transports adds their depth displacements. -/
theorem transport_trans (d e : ℝ) :
    (TwoWireTurnMovie.transport d).trans (TwoWireTurnMovie.transport e) =
      TwoWireTurnMovie.transport (d + e) := by
  have htr (w : ℝ × ℝ) : TwoWireTurnMovie.transverse (TwoWireTurnMovie.shear d w) =
      TwoWireTurnMovie.transverse w := by
    simp [TwoWireTurnMovie.transverse, TwoWireTurnMovie.shear]; ring
  ext w
  · change (TwoWireTurnMovie.shear e (TwoWireTurnMovie.shear d w)).1 =
      (TwoWireTurnMovie.shear (d + e) w).1
    rw [TwoWireTurnMovie.shear, htr w]
    simp only [TwoWireTurnMovie.shear]
    ring
  · change (TwoWireTurnMovie.shear e (TwoWireTurnMovie.shear d w)).2 =
      (TwoWireTurnMovie.shear (d + e) w).2
    rw [TwoWireTurnMovie.shear, htr w]
    simp only [TwoWireTurnMovie.shear]
    ring

/-- Reversing an ambient shear transport negates its depth displacement. -/
theorem transport_symm_eq (d : ℝ) :
    (TwoWireTurnMovie.transport d).symm = TwoWireTurnMovie.transport (-d) := by
  ext w <;> rfl

/-- Collared quadratic RII bigon geometry: end collaring preserves the two crossings at
`1/4` and `3/4` with opposite signs `+1/2` and `-1/2`, unfolds them through a single
quadratic tangency at `(s, t) = (1/4, 1/2)` with nonzero depth `-3/16` and velocity
`4/3`, and leaves no projected crossings for `s > 1/4` (Paper F l.822–825, 1272–1283). -/
theorem collared_tangency_and_crossing_summary :
    (∀ t : I, TwoWireTurnMovie.horizontal 0 (TwoWireTurnMovie.clock t) = 0 ↔
      (t : ℝ) = 1 / 4 ∨ (t : ℝ) = 3 / 4) ∧
    (∀ s t : I, 1 / 4 < (s : ℝ) → 0 < TwoWireTurnMovie.horizontal s t) ∧
    (∀ t : ℝ, TwoWireTurnMovie.horizontal (1 / 4) t = (2 * t - 1) ^ 2 ∧
      TwoWireTurnMovie.depth (1 / 4) (1 / 2) = -3 / 16 ∧
      deriv (fun s => TwoWireTurnMovie.horizontal s (1 / 2)) (1 / 4) = 4 / 3) ∧
    (deriv (fun u => TwoWireTurnMovie.horizontal 0 (TwoWireTurnMovie.clock u)) (1 / 4) *
        TwoWireTurnMovie.depth 0 (TwoWireTurnMovie.clock (1 / 4)) = 1 / 2 ∧
      deriv (fun u => TwoWireTurnMovie.horizontal 0 (TwoWireTurnMovie.clock u)) (3 / 4) *
        TwoWireTurnMovie.depth 0 (TwoWireTurnMovie.clock (3 / 4)) = -1 / 2) :=
  ⟨TwoWireTurnMovie.collared_crossings, TwoWireTurnMovie.after_tangency,
    TwoWireTurnMovie.tangency, TwoWireTurnMovie.collared_signs⟩

/-- The bigon-removal vs. full-twist circuit dichotomy in the parallel two-wire chart
(Paper F l.822–825, 1272–1283, 1539–1545): the quadratic excursion has opposite crossing
signs (`+1/2` and `-1/2`), admits an explicit foam homotopy equivalence to `swapArcs`
transporting the marked foot cut back to the direct cylinder, whereas the full circuit
at `t = 3/4` has positive second crossing sign and admits no reduction to any single
crossingless foam object. -/
theorem bigon_vs_circuit_dichotomy {R k : Type} [CommRing R] [Nontrivial R] [CommRing k]
    [Algebra k R] [Invertible (2 : R)] {P : Gl2.Pigments R} :
    (deriv (TwoWireTurnMovie.horizontal 0) (1 / 4) * TwoWireTurnMovie.depth 0 (1 / 4) *
      (deriv (TwoWireTurnMovie.horizontal 0) (3 / 4) * TwoWireTurnMovie.depth 0 (3 / 4)) =
        -1 / 4) ∧
    Nonempty (Gl2.Tangle.Cx.HEquiv
      (TwoWireTurnMovie.readBigon (P := P) (k := k) TwoWireTurnMovie.secondSign).complex
      (Gl2.Tangle.Cx.single Gl2.Tangle.FoamCat.swapArcs 0)) ∧
    (∀ (X : Gl2.Tangle.FoamCat P k Bool) (t : I) (ht : (t : ℝ) = 3 / 4),
      ¬ Nonempty (Gl2.Tangle.Cx.HEquiv
        (TwoWireTurnMovie.readBigon (P := P) (k := k)
          ⟨deriv (fun r : ℝ => Real.cos (2 * Real.pi * r)) t *
              (TwoWireCorner.points (TwoWireCorner.circuit t)).2.im, by
            rw [TwoWireCorner.circuit_crossing_sign t
              ((TwoWireCorner.circuit_crossings t).mpr (Or.inr ht))]
            positivity⟩).complex
        (Gl2.Tangle.Cx.single X 0))) := by
  refine ⟨?_, ⟨TwoWireTurnMovie.remove⟩,
    fun X t ht => TwoWireTurnMovie.circuit_obstruction X t ht⟩
  rw [TwoWireTurnMovie.initial_signs.1, TwoWireTurnMovie.initial_signs.2]
  norm_num

/-- Unified geometric record packaging a meridional subdivision, transverse core positions,
and tilt/height parameters for the reflected-bend split-hoop and two-wire bigon chart. -/
structure MeridionalBigonGeometryPackage (n : ℕ) where
  /-- The longitudinal subdivision of the meridional solid torus. -/
  subdivision : MeridionalCut.Subdivision n
  /-- Positive core point in the meridional disk. -/
  posCore : MeridionalCut.Disk
  /-- Negative core point in the meridional disk. -/
  negCore : MeridionalCut.Disk
  /-- Positive oblique viewing tilt for the reflected split hoop. -/
  tilt : ℝ
  /-- Positivity of the oblique viewing tilt. -/
  tiltPos : 0 < tilt
  /-- Exterior wire height separated from the unit meridional disk. -/
  wireHeight : ℝ
  /-- Strict separation of the exterior wire from the meridional disk. -/
  wireOutside : 1 < wireHeight ∨ wireHeight < -1

/-- Combined geometric consequence of `MeridionalBigonGeometryPackage`: normal-framing
uniqueness on the subdivision, split-hoop opposite-sign crossings, and collared bigon
tangency unfolding. -/
theorem MeridionalBigonGeometryPackage.summary {n : ℕ}
    (G : MeridionalBigonGeometryPackage n) :
    (∀ i, G.subdivision.interval i ⊆ (MeridionalCut.Subdivision.uniform 0).interval 0) ∧
    (Function.Injective (fun p : ℝ × ℝ => ReflectedMeridian.diagram G.tilt (0, p)) ∧
      ReflectedMeridian.crossingDet G.tilt 0 1 * ReflectedMeridian.crossingDet G.tilt 0 (-1) =
        -1) ∧
    (∀ t : I, TwoWireTurnMovie.horizontal 0 (TwoWireTurnMovie.clock t) = 0 ↔
      (t : ℝ) = 1 / 4 ∨ (t : ℝ) = 3 / 4) := by
  have hsplit := splitHoop_crossing_geometry G.tiltPos G.wireOutside
  exact ⟨subdivision_refines_uniform_zero G.subdivision,
    ⟨hsplit.1, hsplit.2.2.2.2.2.2⟩, TwoWireTurnMovie.collared_crossings⟩

end TwoWireBigonAssembly

end GeometryAssembly

/-! ## Section 4: Split-meridian matrix trace contraction and reduced cyclic recut -/

section TraceAndRecut

section MatrixTraceContraction

variable (k : Type) [CommRing k] {Idx : Type} [DecidableEq Idx]

/-- The matrix-trace projection onto the reference corner `(s, s)` at bar length zero,
vanishing on all off-diagonal length-zero entries and all positive-length cyclic words
(Paper F l.569–576, 1211–1212). -/
def traceProj (s : Idx) :
    MeridianMatrixTrace.Chains Idx k →ₗ[k] MeridianMatrixTrace.Chains Idx k :=
  Finsupp.linearCombination k fun w : MeridianMatrixTrace.Word Idx =>
    match w with
    | (a, []) => if a.1 = a.2 then Finsupp.single ((s, s), []) (1 : k) else 0
    | (_, _ :: _) => 0

/-- Evaluation of `traceProj` on a bar-length-zero matrix unit. -/
theorem traceProj_single_empty (s : Idx) (a : MeridianMatrixTrace.Entry Idx) :
    traceProj k s (Finsupp.single (a, []) (1 : k)) =
      if a.1 = a.2 then Finsupp.single ((s, s), []) (1 : k) else 0 := by
  simp [traceProj]

/-- Evaluation of `traceProj` on any positive-length cyclic matrix word vanishes. -/
theorem traceProj_single_cons (s : Idx) (a b : MeridianMatrixTrace.Entry Idx)
    (rest : List (MeridianMatrixTrace.Entry Idx)) :
    traceProj k s (Finsupp.single (a, b :: rest) (1 : k)) = 0 := by
  simp [traceProj]

/-- Universal split-meridian matrix-trace chain contraction identity on all chains
(Paper F l.427–438, 569–576, 1211–1212): the splitting homotopy contracts every
Hochschild chain onto its scalar matrix trace in the reference corner `(s, s)`. -/
theorem meridian_matrix_trace_contraction (s : Idx) (x : MeridianMatrixTrace.Chains Idx k) :
    MeridianMatrixTrace.boundary k (MeridianMatrixTrace.homotopy k s x) +
      MeridianMatrixTrace.homotopy k s (MeridianMatrixTrace.boundary k x) =
      x - traceProj k s x := by
  let L₁ : MeridianMatrixTrace.Chains Idx k →ₗ[k] MeridianMatrixTrace.Chains Idx k :=
    (MeridianMatrixTrace.boundary k).comp (MeridianMatrixTrace.homotopy k s) +
      (MeridianMatrixTrace.homotopy k s).comp (MeridianMatrixTrace.boundary k)
  let L₂ : MeridianMatrixTrace.Chains Idx k →ₗ[k] MeridianMatrixTrace.Chains Idx k :=
    LinearMap.id - traceProj k s
  suffices h : L₁ = L₂ from LinearMap.congr_fun h x
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  rcases w with ⟨a, _ | ⟨b, rest⟩⟩
  · simpa [L₁, L₂, traceProj_single_empty] using
      MeridianMatrixTrace.contract_empty k s a
  · simpa [L₁, L₂, traceProj_single_cons] using
      MeridianMatrixTrace.contract_nonempty k s a b rest

/-- The split-meridian matrix-trace projection is idempotent on all chains. -/
theorem traceProj_idempotent (s : Idx) (x : MeridianMatrixTrace.Chains Idx k) :
    traceProj k s (traceProj k s x) = traceProj k s x := by
  suffices h : (traceProj k s).comp (traceProj k s) = traceProj k s from
    LinearMap.congr_fun h x
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  rcases w with ⟨a, _ | ⟨b, rest⟩⟩
  · by_cases ha : a.1 = a.2 <;> simp [traceProj, ha]
  · simp [traceProj]

/-- On any chain supported purely in nonzero quantum degree, the matrix-trace projection
vanishes identically (Paper F l.254–266, 1211–1212). -/
theorem traceProj_eq_zero_of_quantum_ne_zero (weight : Idx → ℤ) (s : Idx)
    (x : MeridianMatrixTrace.Chains Idx k) {q : ℤ} (hq : q ≠ 0)
    (hdeg : ∀ w ∈ x.support, MeridianMatrixTrace.quantum weight w = q) :
    traceProj k s x = 0 := by
  have h1 := meridian_matrix_trace_contraction k s x
  have h2 := MeridianMatrixTrace.contract_quantum k weight s x hq hdeg
  have hsub : x - traceProj k s x = x := h1.symm.trans h2
  exact sub_eq_self.mp hsub

/-- Every cycle in the split-meridian matrix-unit Hochschild complex is homologous to its
scalar matrix trace via the explicit primitive `homotopy k s x`. -/
theorem cycle_sub_traceProj_eq_boundary (s : Idx) (x : MeridianMatrixTrace.Chains Idx k)
    (hcyc : MeridianMatrixTrace.boundary k x = 0) :
    MeridianMatrixTrace.boundary k (MeridianMatrixTrace.homotopy k s x) =
      x - traceProj k s x := by
  simpa [hcyc] using meridian_matrix_trace_contraction k s x

/-- Every cycle supported in a nonzero quantum slice is an explicit boundary in the
split-meridian matrix-unit Hochschild complex (Paper F l.254–266, 1211–1212). -/
theorem nonzero_quantum_cycle_exact (weight : Idx → ℤ) (s : Idx)
    (x : MeridianMatrixTrace.Chains Idx k) {q : ℤ} (hq : q ≠ 0)
    (hdeg : ∀ w ∈ x.support, MeridianMatrixTrace.quantum weight w = q)
    (hcyc : MeridianMatrixTrace.boundary k x = 0) :
    MeridianMatrixTrace.boundary k (MeridianMatrixTrace.homotopy k s x) = x := by
  rw [cycle_sub_traceProj_eq_boundary k s x hcyc,
    traceProj_eq_zero_of_quantum_ne_zero k weight s x hq hdeg, sub_zero]

/-- On the bare meridian circle (`false` = undotted vacuum of weight `-1`, `true` = dotted
vacuum of weight `+1`), both normalized longitude generators have quantum degree `4`,
the one-slot generator `X[X]` is an explicit boundary via `homotopy`, and the two-slot
generator has boundary `2 • oneSlot` (Paper F l.427–438, 1211–1223). -/
theorem longitude_generators_quantum_and_contraction (s : Bool) :
    let weight : Bool → ℤ := fun b => if b then 1 else -1
    let oneSlot : MeridianMatrixTrace.Chains Bool k :=
      Finsupp.single (MeridianMatrixTrace.dot, [MeridianMatrixTrace.dot]) 1
    let twoSlots : MeridianMatrixTrace.Chains Bool k :=
      Finsupp.single ((false, false), [MeridianMatrixTrace.dot, MeridianMatrixTrace.dot]) 1 +
      Finsupp.single ((true, true), [MeridianMatrixTrace.dot, MeridianMatrixTrace.dot]) 1
    MeridianMatrixTrace.quantum weight (MeridianMatrixTrace.dot, [MeridianMatrixTrace.dot]) = 4 ∧
    MeridianMatrixTrace.quantum weight
      ((false, false), [MeridianMatrixTrace.dot, MeridianMatrixTrace.dot]) = 4 ∧
    MeridianMatrixTrace.quantum weight
      ((true, true), [MeridianMatrixTrace.dot, MeridianMatrixTrace.dot]) = 4 ∧
    MeridianMatrixTrace.boundary k oneSlot = 0 ∧
    MeridianMatrixTrace.boundary k (MeridianMatrixTrace.homotopy k s oneSlot) = oneSlot ∧
    MeridianMatrixTrace.boundary k twoSlots = (2 : k) • oneSlot := by
  intro weight oneSlot twoSlots
  obtain ⟨h1, h2⟩ := MeridianMatrixTrace.longitude_faces (k := k)
  refine ⟨by decide, by decide, by decide, h1, ?_, ?_⟩
  · have hc := MeridianMatrixTrace.contract_nonempty k s MeridianMatrixTrace.dot
      MeridianMatrixTrace.dot []
    simpa [oneSlot, h1] using hc
  · rw [h2, two_smul]

end MatrixTraceContraction

section SpecializationCompatibility

open Gl2.Tangle FoamCat Reduced

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Gl2.Pigments R} {C Idx : Type} (F : Idx → Cx (FoamCat P k C))

/-- The `T = 0` cyclic trace specialization carries every bar-length-zero identity
insertion to the corresponding reduced identity insertion (Paper F l.266, 1196–1200). -/
theorem specializeTrace_insert_id (a : Idx) :
    (specializeTrace F).f
        (Strict.Trace.insertZero (Strict.Bimodule.diagonal (FoamCat.dgCatOn F)) a
          ((FoamCat.dgCatOn F).id a)) =
      Strict.Trace.insertZero (Strict.Bimodule.diagonal (Reduced.dgCatOn F)) a
        ((Reduced.dgCatOn F).id a) :=
  specializeTrace_insert F a ((FoamCat.dgCatOn F).id a)

/-- The `T = 0` cyclic trace specialization carries any `ResidueBead` on a family of
finite foam complexes to an explicit boundary relating the specialized bead cycle and
the reduced length-zero identity insertion (Paper F l.263–266, 1196–1200,
Paper X l.4430–4433). -/
theorem specializeTrace_residueBead {a b : Idx}
    (B : Strict.Trace.ResidueBead (C := FoamCat.dgCatOn F) a b) :
    (Strict.Trace.complex (Strict.Bimodule.diagonal (Reduced.dgCatOn F))).d
        ((specializeTrace F).f
          (Strict.Trace.normalize (Strict.Bimodule.diagonal (FoamCat.dgCatOn F))
            B.rawPrimitive)) =
      (show Strict.Trace.Chains (Strict.Bimodule.diagonal (Reduced.dgCatOn F)) from
        (specializeTrace F).f
          (Strict.Trace.normalize (Strict.Bimodule.diagonal (FoamCat.dgCatOn F))
            B.rawCycle)) -
        Strict.Trace.insertZero (Strict.Bimodule.diagonal (Reduced.dgCatOn F)) a
          ((Reduced.dgCatOn F).id a) :=
  B.sew_boundary (specializationCoefficient F)

/-- Chain-map formulation of shuffle compatibility for the `T = 0` cyclic bar
specialization on external products of foam families (Paper F l.262–266, 562–576). -/
theorem specializeTrace_shuffle_comp {D J : Type} (G : J → Cx (FoamCat P k D)) :
    (Strict.Trace.pushHom ((specializationCoefficient F).boxtimesAlong
        (specialization F) (specialization G) (specializationCoefficient G))).comp
      (Strict.Trace.shuffle (Strict.Bimodule.diagonal (FoamCat.dgCatOn F))
        (Strict.Bimodule.diagonal (FoamCat.dgCatOn G))) =
    (Strict.Trace.shuffle (Strict.Bimodule.diagonal (Reduced.dgCatOn F))
      (Strict.Bimodule.diagonal (Reduced.dgCatOn G))).comp
      ((specializeTrace F).tensorMap (specializeTrace G)) := by
  apply GComplex.Hom.ext
  apply TensorProduct.ext'
  intro x y
  change (Strict.Trace.pushHom ((specializationCoefficient F).boxtimesAlong
      (specialization F) (specialization G) (specializationCoefficient G))).f
      ((Strict.Trace.shuffle (Strict.Bimodule.diagonal (FoamCat.dgCatOn F))
        (Strict.Bimodule.diagonal (FoamCat.dgCatOn G))).f (x ⊗ₜ[k] y)) =
    (Strict.Trace.shuffle (Strict.Bimodule.diagonal (Reduced.dgCatOn F))
      (Strict.Bimodule.diagonal (Reduced.dgCatOn G))).f
      (((specializeTrace F).tensorMap (specializeTrace G)).f (x ⊗ₜ[k] y))
  rw [GComplex.Hom.tensorMap_tmul]
  exact specializeTrace_shuffle F G x y

end SpecializationCompatibility

section ReducedRecutCompatibility

open Gl2.Tangle CyclicRecut

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R} {A B : Type}

/-- Two-step reduced placement preserves identity morphisms. -/
theorem reducedPlacementMap_id (X : FoamCat₀ P k (A ⊕ B)) (Y : FoamCat₀ P k (B ⊕ A)) :
    reducedPlacementMap (𝟙 X) (𝟙 Y) = 𝟙 (reducedPlacement X Y) := by
  change reducedPlacementMap ((FoamCat₀.reduce P k _).map (𝟙 X.as))
    ((FoamCat₀.reduce P k _).map (𝟙 Y.as)) = 𝟙 _
  rw [reducedPlacementMap, PlanarStack.reducedMap_reduce, PlanarStack.map_id,
    CategoryTheory.Functor.map_id]
  exact reducedCloseSeam.map_id _

/-- Two-step reduced placement is functorial in both reduced foam arguments. -/
theorem reducedPlacementMap_comp {X₁ X₂ X₃ : FoamCat₀ P k (A ⊕ B)}
    {Y₁ Y₂ Y₃ : FoamCat₀ P k (B ⊕ A)}
    (f : X₁ ⟶ X₂) (f' : X₂ ⟶ X₃) (g : Y₁ ⟶ Y₂) (g' : Y₂ ⟶ Y₃) :
    reducedPlacementMap (f ≫ f') (g ≫ g') =
      reducedPlacementMap f g ≫ reducedPlacementMap f' g' := by
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X₁.as) (Y := X₂.as) f
  obtain ⟨f', rfl⟩ := FoamCat₀.map_surjective (X := X₂.as) (Y := X₃.as) f'
  obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := Y₁.as) (Y := Y₂.as) g
  obtain ⟨g', rfl⟩ := FoamCat₀.map_surjective (X := Y₂.as) (Y := Y₃.as) g'
  rw [reducedPlacementMap, reducedPlacementMap, reducedPlacementMap,
    ← Functor.map_comp, ← Functor.map_comp,
    PlanarStack.reducedMap_reduce, PlanarStack.reducedMap_reduce,
    PlanarStack.reducedMap_reduce, PlanarStack.map_comp,
    Functor.map_comp, Functor.map_comp]

/-- Rotating the cut to the opposite boundary side and back is the identity on reduced
placements (Paper X l.1757–1760, Paper F l.262–266). -/
theorem reducedRotate_involution (X : FoamCat₀ P k (A ⊕ B)) (Y : FoamCat₀ P k (B ⊕ A)) :
    (reducedRotate X Y).hom ≫ (reducedRotate Y X).hom = 𝟙 (reducedPlacement X Y) := by
  rw [reducedRotate_hom_reverse X Y, Iso.hom_inv_id]

/-- Conjugate-naturality of the opposite-side recut isomorphism on reduced foam arrows. -/
theorem reducedRotate_conjugate {X X' : FoamCat₀ P k (A ⊕ B)}
    {Y Y' : FoamCat₀ P k (B ⊕ A)} (f : X ⟶ X') (g : Y ⟶ Y') :
    (reducedRotate X Y).hom ≫ reducedPlacementMap g f ≫ (reducedRotate X' Y').inv =
      reducedPlacementMap f g := by
  rw [← Category.assoc, reducedRotate_natural f g, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Closing a matched seam in the homogeneous `T = 0` foam category annihilates the
signed port potential completely (Paper F l.1196–1200, 1599–1613, 1628–1637). -/
theorem reducedCloseSeam_portPotential_zero [Fintype A]
    (X : FoamCat P k (A ⊕ A)) (outWeight inWeight : A ⊕ A → k)
    (hLeft : ∀ a, outWeight (.inl a) = inWeight (.inr a))
    (hRight : ∀ a, outWeight (.inr a) = inWeight (.inl a)) :
    (reducedCloseSeam (P := P) (k := k) (A := A)).map
        ((FoamCat₀.reduce P k (A ⊕ A)).map (PlanarStack.portPotential X outWeight inWeight)) =
      0 := by
  have hmatch : ∀ c : A ⊕ A, c ∉ Set.range (SeamedWeb.closeEmbedding (A ⊕ A)) →
      outWeight c = inWeight (Equiv.sumComm A A c) := by
    intro c _
    cases c with
    | inl a => exact hLeft a
    | inr a => exact hRight a
  rw [reducedSew_portPotential (Equiv.sumComm A A) (SeamedWeb.closeEmbedding (A ⊕ A))
    X outWeight inWeight hmatch]
  have hzero :
      PlanarStack.portPotential
          ((sew (Equiv.sumComm A A) (SeamedWeb.closeEmbedding (A ⊕ A))).obj X)
        (outWeight ∘ SeamedWeb.closeEmbedding (A ⊕ A))
        (inWeight ∘ Equiv.sumComm A A ∘ SeamedWeb.closeEmbedding (A ⊕ A)) = 0 := by
    simp [PlanarStack.portPotential]
  rw [hzero, Functor.map_zero]

/-- Two-sided planar stacking followed by `reducedCloseSeam` annihilates the reduced
glued port potential whenever both the `B`-seam and `A`-seam port weights match
(Paper F l.1628–1637, Paper X l.4406–4418). -/
theorem reducedTwoSided_portPotential_zero [Fintype A] [Fintype B]
    (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ A))
    (outLeft inLeft : A ⊕ B → k) (outRight inRight : B ⊕ A → k)
    (hB₁ : ∀ b, outLeft (.inr b) = inRight (.inl b))
    (hB₂ : ∀ b, outRight (.inl b) = inLeft (.inr b))
    (hA₁ : ∀ a, outLeft (.inl a) = inRight (.inr a))
    (hA₂ : ∀ a, outRight (.inr a) = inLeft (.inl a)) :
    (reducedCloseSeam (P := P) (k := k) (A := A)).map
        ((FoamCat₀.reduce P k (A ⊕ A)).map
          (PlanarStack.glue.map
            (PlanarStack.portPotential (FoamCat.tensorObj X Y)
              (Sum.elim outLeft outRight) (Sum.elim inLeft inRight)))) = 0 := by
  rw [PlanarStack.reduced_glue_portPotential X Y outLeft inLeft outRight inRight hB₁ hB₂]
  exact reducedCloseSeam_portPotential_zero (PlanarStack.obj X Y)
    (Sum.elim (outLeft ∘ Sum.inl) (outRight ∘ Sum.inr))
    (Sum.elim (inLeft ∘ Sum.inl) (inRight ∘ Sum.inr)) hA₁ hA₂

end ReducedRecutCompatibility

end TraceAndRecut

end ExoticS4.Annular.WireMeridionalRepresentationAssembly
