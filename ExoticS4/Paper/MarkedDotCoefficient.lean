module

public import ExoticS4.Lib.Annular.VacuumSections
public import ExoticS4.Paper.MarkedDiskWeightOne
public import ExoticS4.Paper.SeamCylinderCuts
public import ExoticS4.Paper.SignedCocenterSaddles
public import ExoticS4.Lib.Annular.RadialInvariants

/-!
# The degree-two coefficient of a specified annular arrow

Take the marked adjoint on a finite test, project along the unit triangle,
and take its bottom cohomology. This constructs the rational arrow in the
actual coefficient before any adjoint identification (X 4721–4745).

Combining a marked horizontal disk cut (`SeamVolume.DiskCut`) that detects the
ordinary dot with diagonal matching functors on the balanced powers produces
both the adjoint inclusion and its isomorphism with the weight-one coefficient
without requiring a Hochschild-level quasi-isomorphism (X 4454–4467, 4721–4745).
-/

@[expose] public noncomputable section

open CategoryTheory Limits DerivedCategory Pretriangulated TauCeti
open scoped TensorProduct

namespace ExoticS4.Annular

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)
  {M : DerivedCategory D.coordinates.Rep} [M.IsGE 2] (j : D.defect ⟶ M)
  (V : D.coordinates.Rep) (finite : Module.Finite k V)

local notation "test" => D.coordinates.finiteSingle V finite 2

/-- The bottom edge on the given annular arrow from the realized test.
For the two-strand dot, its target is the cohomology of the same unit cofiber
that is used in the radial boundary argument (X 4731–4745). -/
def DefectRealization.markedCoefficient
    (f : D.L.obj test ⟶ C.derivedRepresentable one) : V ⟶ (homologyFunctor _ 2).obj M :=
  (bottomSectionsEquiv V M).symm (D.adjunctionOnUnit.hom.app (Opposite.op test) f ≫ j)

/-- The specified coefficient vanishes exactly on the image of ordinary maps
to the unit. This detects the marked dot without a choice of basis or an
identification of the coefficient with the adjoint (X 4731–4745). -/
theorem DefectRealization.markedCoefficient_zero_iff
    {boundary : M ⟶ D.coordinates.unit⟦(1 : ℤ)⟧}
    (triangle : Triangle.mk D.defectUnit j boundary ∈ distTriang _)
    (f : D.L.obj test ⟶ C.derivedRepresentable one) :
    D.markedCoefficient j V finite f = 0 ↔ f ∈ Set.range (D.unitComparison test) := by
  let T := Triangle.mk D.defectUnit j boundary
  have z : bottomSectionsEquiv V M 0 = 0 := by
    change ((singleFunctor _ 2).map 0 ≫ _) ≫ _ = _
    simp
  rw [DefectRealization.markedCoefficient, Equiv.symm_apply_eq, z]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := T.coyoneda_exact₂ triangle (D.adjunctionOnUnit.hom.app (Opposite.op test) f) h
    exact ⟨g, (D.adjunctionOnUnit.app (Opposite.op test)).toEquiv.injective
      ((D.adjunction_unitComparison test g).trans hg.symm)⟩
  · rintro ⟨g, rfl⟩
    rw [D.adjunction_unitComparison]
    exact (Category.assoc g D.defectUnit j).trans
      ((congrArg (g ≫ ·) (comp_distTriang_mor_zero₁₂ T triangle)).trans comp_zero)

/-- A rational coefficient arrow carries rotation-weight-one vectors into
the actual weight-one kernel. The calculation uses the universal Laurent
parameter, so scalar extension is implicit in the test (X 4738–4745). -/
theorem GradedArcCoordinates.map_weightOne {B : GradedArcCoordinates k} {U W : B.Rep} (f : U ⟶ W)
    (x : B.weightOne U) : f x.val ∈ B.weightOne W := by
  have hx := x.property
  change TensorProduct.map LinearMap.id B.rotationCoordinate.toLinearMap
    (Comodule.coact (R := k) (C := B.coordinate) x.val) -
      x.val ⊗ₜ[k] LaurentPolynomial.T 1 = 0 at hx
  change TensorProduct.map LinearMap.id B.rotationCoordinate.toLinearMap
    (Comodule.coact (R := k) (C := B.coordinate) (f.toLinearMap x.val)) -
      f.toLinearMap x.val ⊗ₜ[k] LaurentPolynomial.T 1 = 0
  rw [sub_eq_zero]
  refine (congrArg (TensorProduct.map LinearMap.id B.rotationCoordinate.toLinearMap)
    (f.map_coact_apply x.val).symm).trans ?_
  simpa only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp,
    TensorProduct.map_tmul, LinearMap.id_apply] using
    congrArg (TensorProduct.map f.toLinearMap (LinearMap.id (R := k) (M := LaurentPolynomial k)))
      (sub_eq_zero.mp hx)

/-- The reading in the specified weight of the very same unit cofiber.
Its value as a vector is the original marked coefficient arrow. -/
def DefectRealization.markedWeightOne
    (f : D.L.obj test ⟶ C.derivedRepresentable one) :
    D.coordinates.weightOne V →ₗ[k] D.coordinates.weightOne ((homologyFunctor _ 2).obj M) :=
  let dot := D.markedCoefficient j V finite f
  (dot.toLinearMap.comp (D.coordinates.weightOne V).subtype).codRestrict _
    (GradedArcCoordinates.map_weightOne dot)

/-- The marked adjoint inclusion from the specified annular class. Its
projection recovers the coefficient constructed from that very class.
The empty-summand test is on the unit cofiber (X 4731–4745). -/
theorem DefectRealization.mono_markedAdjoint
    {boundary : M ⟶ D.coordinates.unit⟦(1 : ℤ)⟧}
    (triangle : Triangle.mk D.defectUnit j boundary ∈ distTriang _)
    {scalar adj : D.coordinates.Rep} [Simple adj] (split : V ≅ scalar ⊞ adj)
    (empty : Subsingleton (scalar ⟶ (homologyFunctor _ 2).obj M))
    (f : D.L.obj test ⟶ C.derivedRepresentable one)
    (detected : f ∉ Set.range (D.unitComparison test)) :
    let dot := D.markedCoefficient j V finite f
    let inc := biprod.inr ≫ split.inv ≫ dot
    Mono inc ∧ split.hom ≫ biprod.snd ≫ inc = dot :=
  adjoint_of_marked_dot split empty _ (fun h =>
    detected ((D.markedCoefficient_zero_iff j V finite triangle f).mp h))

/-- Compute the adjoint inclusion for the actual signed disk cylinder after
placement on the finite test. A reading that vanishes on classical unit maps
can detect the ordinary labelled ball. The equality fixes the coefficient of
the signed movie, including its cylinder shift (X 4454–4464, 4731–4745). -/
theorem DefectRealization.mono_of_disk_reading
    {boundary : M ⟶ D.coordinates.unit⟦(1 : ℤ)⟧}
    (triangle : Triangle.mk D.defectUnit j boundary ∈ distTriang _)
    {scalar adj : D.coordinates.Rep} [Simple adj] (split : V ≅ scalar ⊞ adj)
    (empty : Subsingleton (scalar ⟶ (homologyFunctor _ 2).obj M))
    {G : DerivedGluingTheory k} {U : Type} [AddCommGroup U] [Module k U]
    (cut : SeamVolume.DiskCut G U) (place : U → (D.L.obj test ⟶ C.derivedRepresentable one))
    (read : (D.L.obj test ⟶ C.derivedRepresentable one) → k)
    (classical_zero : ∀ g, read (D.unitComparison test g) = 0)
    (detected : read (place cut.ordinary) ≠ 0) :
    let dot := D.markedCoefficient j V finite (place cut.signed)
    let inc := biprod.inr ≫ split.inv ≫ dot
    Mono inc ∧ split.hom ≫ biprod.snd ≫ inc = dot := by
  apply D.mono_markedAdjoint j V finite triangle split empty
  rintro ⟨g, hg⟩
  apply detected
  rw [← cut.signed_eq_ordinary, ← hg]
  exact classical_zero g

/-- Exhaustion of a constant-`PGL₂` weight-one coefficient using only diagonal
matching functors into the signed disk, without needing a Hochschild-level
quasi-isomorphism (X 4454–4467, 4721–4745). -/
theorem adjoint_iso_of_matching_functors
    {R : Type} [CommRing R] [Invertible (2 : R)] [Algebra k R]
    {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
    {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
    {op : SignedCutOperations T} {cut : GeometricLabelCut B.core B.pure irrep}
    (E : SignedPowerExcision op cut)
    {Adj N : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)}
    (ι : Adj ⟶ N) [Mono ι]
    (power : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (separates : (ObjectProperty.ofObj power).IsSeparating) (feet : ℕ → List Bool)
    (idx : ∀ e, SignedCutIndex (feet e) []) (arity : ∀ e, (idx e).pairs = e)
    (ref : ∀ e, Matching (idx e).pairs)
    (F : ∀ e, DGCat.DGFunctor (Gl2.Annular.matchingDisk hT (ref e)) (T.disk (idx e).pairs))
    (webs : ∀ e, (F e).obj = T.web (m := (idx e).pairs))
    (diagonal : ∀ e a, ((F e).map a a).QuasiIso)
    (read : ∀ e, (power e ⟶ N) ≃ₗ[k] (B.Ann.Hom (B.core (feet e)) (B.core [])).Hdeg 0 2)
    (tensorRule : ∀ e, TauCeti.halfCount (2 * e) 2 ≤ Module.finrank k (power e ⟶ Adj)) :
    IsIso ι := by
  apply isIso_of_power_multiplicity_bound ι power separates
  · intro e
    have := (E.bound_of_matching_functor hT (idx e) (ref e) (F e) (webs e) (diagonal e)).1
    exact Module.Finite.equiv (read e).symm
  · intro e
    have h := (E.bound_of_matching_functor hT (idx e) (ref e) (F e) (webs e) (diagonal e)).2
    rw [arity e] at h
    exact (read e).finrank_eq.le.trans (h.trans (tensorRule e))

end ExoticS4.Annular
