module

public import ExoticS4.Lib.Annular.RadialBoundary
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Constructing the radial connecting line

For the flag line of X 4721–4745, equivariance makes the connecting image fixed
by the upper unipotent subgroup in the adjoint representation. In characteristic
zero its fixed subspace is exactly the upper root line. A nonzero connecting map
therefore has that image. Nonvanishing can be tested on a class killed by the
radial comparison, using the cohomology exact sequence of X 4738–4743.

The geometric triangles, their adjoint coefficient identification, and the
unipotent equivariance remain inputs. In particular a nonzero boundary does not
by itself identify the full weight-one coefficient with the adjoint (PI-074a).
-/

@[expose] public noncomputable section

open CategoryTheory Matrix Pretriangulated

namespace ExoticS4.Annular

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k : Type} [Field k]

/-- In the traceless adjoint representation the upper unipotent fixed subspace
is the upper root line (X 4721–4745). Commuting with `1 + E₁₂` is equivalent to
being fixed by its conjugation action. -/
theorem TracelessMatrices.mem_span_upperAdjointRoot_iff [CharZero k]
    (m : TracelessMatrices k) :
    m ∈ Submodule.span k {upperAdjointRoot k} ↔
      (1 + (upperAdjointRoot k).val) * m.val =
        m.val * (1 + (upperAdjointRoot k).val) := by
  constructor
  · intro hm
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperAdjointRoot, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have hc : (upperAdjointRoot k).val * m.val =
        m.val * (upperAdjointRoot k).val := by
      simpa only [add_mul, mul_add, one_mul, mul_one, add_left_cancel_iff] using h
    have h10 : m.val 1 0 = 0 := by
      simpa [upperAdjointRoot, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) hc
    have hdiag : m.val 1 1 = m.val 0 0 := by
      simpa [upperAdjointRoot, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 1) hc
    have htrace := m.property
    change m.val.trace = 0 at htrace
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag] at htrace
    have h00 : m.val 0 0 = 0 := by
      rw [hdiag, ← two_mul] at htrace
      exact (mul_eq_zero.mp htrace).resolve_left two_ne_zero
    apply Submodule.mem_span_singleton.mpr
    refine ⟨m.val 0 1, ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperAdjointRoot, h10, h00, hdiag]

/-- A nonzero map with upper unipotent fixed image has precisely the upper root
line as its image. The source need not be finite dimensional (X 4738–4744). -/
theorem range_eq_upperAdjointRoot [CharZero k] {V : Type*} [AddCommGroup V] [Module k V]
    (f : V →ₗ[k] TracelessMatrices k) (nonzero : f ≠ 0)
    (fixed : ∀ v, (1 + (upperAdjointRoot k).val) * (f v).val =
      (f v).val * (1 + (upperAdjointRoot k).val)) :
    LinearMap.range f = Submodule.span k {upperAdjointRoot k} := by
  have mem (v : V) : f v ∈ Submodule.span k {upperAdjointRoot k} :=
    (TracelessMatrices.mem_span_upperAdjointRoot_iff _).2 (fixed v)
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    exact nonzero (LinearMap.ext fun v => by simpa using not_exists.mp h v)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (mem v)
  have hc0 : c ≠ 0 := by
    intro h
    exact hv (by simpa [h] using hc.symm)
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact mem v
  · apply Submodule.span_le.mpr
    rintro _ rfl
    refine ⟨c⁻¹ • v, ?_⟩
    rw [map_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

namespace RadialBoundaryData

variable {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
    (R : RadialBoundaryData D)

/-- Forgetting the coaction in the degree-two unit comparison gives the
isomorphism used on radial cohomology classes (X 4738–4743). -/
def underlyingDegreeTwoIso :
    (DerivedCategory.homologyFunctor (ModuleCat k) 2).obj
        (D.coordinates.forgetDerived.obj D.defect) ≅
      (forget₂ D.coordinates.Rep (ModuleCat k)).obj
        ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus) :=
  (D.coordinates.forgetHomology 2).app D.defect ≪≫
    (forget₂ D.coordinates.Rep (ModuleCat k)).mapIso R.degreeTwoIso

/-- The underlying degree-two isomorphism is induced by the specified arrow
of the unit triangle, with the canonical cohomology comparison (X 4738–4743). -/
theorem underlyingDegreeTwoIso_hom :
    R.underlyingDegreeTwoIso.hom =
      (DerivedCategory.homologyFunctor (ModuleCat k) 2).map
        (D.coordinates.forgetDerived.map R.toDplus) ≫
          (D.coordinates.forgetHomology 2).hom.app R.Dplus :=
  ((D.coordinates.forgetHomology 2).hom.naturality R.toDplus).symm

/-- A nonzero class killed by radial comparison forces a nonzero connecting
map. Its image in the unit cofiber survives automatically (X 4738–4743). -/
theorem connecting_ne_zero_of_kernel
    (x : (DerivedCategory.homologyFunctor (ModuleCat k) 2).obj
      (D.coordinates.forgetDerived.obj D.defect))
    (killed : (DerivedCategory.homologyFunctor (ModuleCat k) 2).map R.compare x = 0)
    (nonzero : x ≠ 0) : R.connecting ≠ 0 := by
  obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (DerivedCategory.HomologySequence.exact₁
      (Triangle.mk R.compare R.fromRadial R.radialBoundary) R.radialTriangle 1 2) x killed
  intro h
  apply nonzero
  apply (ConcreteCategory.bijective_of_isIso R.underlyingDegreeTwoIso.hom).injective
  have hv' : (DerivedCategory.HomologySequence.δ
      (Triangle.mk R.compare R.fromRadial R.radialBoundary) 1 2).hom v = x := hv
  have he : R.connecting v = ((DerivedCategory.homologyFunctor (ModuleCat k) 2).map
      (D.coordinates.forgetDerived.map R.toDplus) ≫
        (D.coordinates.forgetHomology 2).hom.app R.Dplus) x := by
    change ((DerivedCategory.homologyFunctor (ModuleCat k) 2).map
      (D.coordinates.forgetDerived.map R.toDplus) ≫
        (D.coordinates.forgetHomology 2).hom.app R.Dplus).hom
          ((DerivedCategory.HomologySequence.δ
            (Triangle.mk R.compare R.fromRadial R.radialBoundary) 1 2).hom v) = _
    rw [hv']
  rw [R.underlyingDegreeTwoIso_hom, map_zero]
  exact he.symm.trans (LinearMap.congr_fun h v)

/-- Construct the radial image-line comparison from a nonzero boundary and its
upper unipotent equivariance, retaining both specified triangles (X 4721–4745).
The full adjoint coefficient identification is retained as an explicit input. -/
def ofUnipotentInvariant [CharZero k] (nonzero : R.connecting ≠ 0)
    (weight : ∀ v, R.connecting v ∈ D.coordinates.weightOne _)
    (fixed : ∀ v, (1 + (upperAdjointRoot k).val) *
        (R.adjoint ⟨R.connecting v, weight v⟩).val =
      (R.adjoint ⟨R.connecting v, weight v⟩).val * (1 + (upperAdjointRoot k).val)) :
    RadialBoundaryGeometry D := by
  let f := R.adjoint.toLinearMap.comp (R.connecting.codRestrict _ weight)
  have hf : f ≠ 0 := by
    intro h
    apply nonzero
    ext v
    have hz : R.adjoint ⟨R.connecting v, weight v⟩ = 0 := LinearMap.congr_fun h v
    exact congrArg Subtype.val (R.adjoint.injective (hz.trans (map_zero R.adjoint).symm))
  have hr : LinearMap.range f = Submodule.span k {upperAdjointRoot k} :=
    range_eq_upperAdjointRoot f hf fixed
  refine { toRadialBoundaryData := R, boundary_range := ?_ }
  change LinearMap.range R.connecting = _
  have he : R.connecting =
      ((D.coordinates.weightOne _).subtype.comp R.adjoint.symm.toLinearMap).comp f := by
    ext v
    exact (congrArg Subtype.val (R.adjoint.symm_apply_apply
      ⟨R.connecting v, weight v⟩)).symm
  rw [he, LinearMap.range_comp, hr]

/-- A killed comparison class supplies nonvanishing for the same construction
of the radial connecting line (X 4738–4745). -/
def ofKernelClass [CharZero k]
    (x : (DerivedCategory.homologyFunctor (ModuleCat k) 2).obj
      (D.coordinates.forgetDerived.obj D.defect))
    (killed : (DerivedCategory.homologyFunctor (ModuleCat k) 2).map R.compare x = 0)
    (nonzero : x ≠ 0)
    (weight : ∀ v, R.connecting v ∈ D.coordinates.weightOne _)
    (fixed : ∀ v, (1 + (upperAdjointRoot k).val) *
        (R.adjoint ⟨R.connecting v, weight v⟩).val =
      (R.adjoint ⟨R.connecting v, weight v⟩).val * (1 + (upperAdjointRoot k).val)) :
    RadialBoundaryGeometry D :=
  R.ofUnipotentInvariant (R.connecting_ne_zero_of_kernel x killed nonzero) weight fixed

end RadialBoundaryData

end ExoticS4.Annular
