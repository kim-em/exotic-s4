module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.PolynomialPresentation
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Reduced
import TauCeti.RingTheory.FiniteType.PointSeparation

/-! # Projectivizing the density test for the constant cuff holonomies -/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv

namespace ExoticS4.Handles

universe u

variable {K : Type u} [Field K]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) K
local notation "Oₚ" => ProjectiveGeneralLinear.coordinateHopfAlgebra 2 K

/-- The projective point of a determinant-one cuff holonomy is its image under
the represented conjugation morphism (X l.5504–5513, 5615–5619). -/
def projectiveCuffPoint : SL₂ →* WithConv (Oₚ →ₐ[K] K) :=
  (BialgHom.mapDomain (SpecialLinear.conjugationMap 2 K).hom).comp
    (SpecialLinear.pointsMulEquiv (R := K) (A := K) 2).symm.toMonoidHom

private theorem projectiveCuffPoint_surjective [IsAlgClosed K] :
    Function.Surjective (projectiveCuffPoint (K := K)) := by
  exact (SpecialLinear.mapPointsFunctor_conjugationMap_app_surjective 2 (R := K) K).comp
    (SpecialLinear.pointsMulEquiv (R := K) (A := K) 2).symm.surjective

/-- Over an algebraically closed field, polynomial density of determinant-one
lifts gives density in the projective coordinate algebra (X l.5615–5619). -/
theorem projectiveCuffPoint_dense [IsAlgClosed K] (a b : SL₂)
    (dense : ∀ P : MvPolynomial (Fin 2 × Fin 2) K,
      (∀ g ∈ Subgroup.closure {a, b}, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0) →
      ∀ g : SL₂, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0)
    (f : Oₚ)
    (hf : ∀ g ∈ Subgroup.closure {projectiveCuffPoint a, projectiveCuffPoint b},
      g.ofConv f = 0) : f = 0 := by
  let _ : IsReduced Oₚ := Algebra.isReduced_of_isGeometricallyReduced K
  refine TauCeti.eq_of_forall_algHom_apply_eq (k := K) (K := K) fun q => ?_
  obtain ⟨g, hg⟩ := projectiveCuffPoint_surjective (toConv q)
  have heval : (projectiveCuffPoint g).ofConv f = q f :=
    congrArg (fun p : WithConv (Oₚ →ₐ[K] K) => p.ofConv f) hg
  let π := SpecialLinear.conjugationMap 2 K
  let E := SpecialLinear.polynomialPresentation K 2
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (E (π.hom f))
  have hpull : π.hom f = E.symm (Ideal.Quotient.mk _ P) := by
    rw [hP, E.symm_apply_apply]
  have hvalue (s : SL₂) : (projectiveCuffPoint s).ofConv f =
      MvPolynomial.eval (fun ij => s.val ij.1 ij.2) P := by
    simp only [projectiveCuffPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      BialgHom.mapDomain_apply_apply]
    rw [hpull, SpecialLinear.polynomialPresentation_symm_mk]
    simp only [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    congr 2
    funext ij
    exact SpecialLinear.ofConv_pointsMulEquiv_symm_genericMatrix K 2 s ij.1 ij.2
  rw [map_zero, ← heval, hvalue]
  refine dense P ?_ g
  intro s hs
  rw [← hvalue]
  apply hf
  simpa only [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton] using
    Subgroup.mem_map_of_mem (projectiveCuffPoint (K := K)) hs

end ExoticS4.Handles
