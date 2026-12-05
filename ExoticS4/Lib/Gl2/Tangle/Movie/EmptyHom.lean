/- An actual foam Hom coordinate over the full coefficient ring (F l.1201–1247). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Reduction

/-!
# Empty-web base Hom

Over the full matrix coefficient ring `R`, the actual degree-zero endomorphisms
of the empty web are exactly scalars: there is only one matrix entry and every
scalar multiple of the identity is generated. This is a foam-Hom equivalence,
not the free-module example in `SingleHom`.

This result uses `FoamCat P R`, rather than the integral lattice `FoamCat P k`
inside a larger generic-fibre ring `R`. The latter requires proving that the
entry lies in `algebraMap k R` and that this map is injective; neither follows
from delooping or Gaussian elimination. No integral movie-Hom bound is asserted.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.MovieTool
open CategoryTheory
variable {R : Type} [CommRing R] [Invertible (2 : R)] (P : Pigments R)

/-- The empty web in quantum shift zero, over the matrix coefficient ring. -/
def emptyFoam : FoamCat P R Empty :=
  ⟨Empty, ⟨1, Function.Embedding.refl Empty⟩, 0⟩

/-- Its sole matrix entry is a linear coordinate on the actual generated lattice. -/
def emptyCoordinate : (emptyFoam P ⟶ emptyFoam P) →ₗ[R] R where
  toFun f := f.val (fun e => nomatch e) (fun e => nomatch e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every actual empty-web endomorphism is reconstructed from its one entry. -/
theorem empty_scalar (f : emptyFoam P ⟶ emptyFoam P) :
    emptyCoordinate P f • 𝟙 (emptyFoam P) = f := by
  apply FoamCat.hom_ext
  ext σ τ
  change emptyCoordinate P f * (emptyFoam P).web.proj σ τ = f.val σ τ
  dsimp only [emptyFoam] at σ τ
  simp only [emptyFoam, emptyCoordinate, Int.reduceSub, LinearMap.coe_mk, AddHom.coe_mk,
    Web.proj, Web.chi, Web.Adm, Set.mem_range, Function.Embedding.refl_apply,
    IsEmpty.exists_iff, not_false_eq_true, Equiv.Perm.coe_one, id_eq, imp_self, implies_true,
    ↓reduceIte, Subsingleton.elim σ τ, Subsingleton.elim τ (fun e : Empty => nomatch e),
    Matrix.diagonal_apply_eq, mul_one]
  exact congrArg₂ f.val (funext fun e => Empty.elim e) (funext fun e => Empty.elim e)

/-- A proved base-Hom equivalence in the generated foam category over `R` itself. -/
def emptyHomEquiv : (emptyFoam P ⟶ emptyFoam P) ≃ₗ[R] R where
  __ := emptyCoordinate P
  invFun r := r • 𝟙 (emptyFoam P)
  left_inv := empty_scalar P
  right_inv r := by
    change r * (emptyFoam P).web.proj (fun e => nomatch e) (fun e => nomatch e) = r
    simp [emptyFoam, Web.proj, Web.Adm, Web.chi]

/-- A concrete single-term foam certificate, with no base-Hom equivalence parameter. -/
def emptySimple (n : ℤ) : Cx.SimpleLocalHom (k := R)
    (Cx.single (emptyFoam P) n) (Cx.single (emptyFoam P) n) :=
  Cx.singleSimpleLocalHom n (emptyHomEquiv P)

/-- Once raw cancellation programs end at the empty web over `R`, both the
cancellation maps and the base-Hom coordinate are supplied by the infrastructure. -/
theorem compare_empty_programs {K L : Cx (FoamCat P R Empty)} {n : ℤ}
    (r : Cx.ReductionToSingle (emptyFoam P) n K)
    (s : Cx.ReductionToSingle (emptyFoam P) n L) {φ ψ : K ⟶ L}
    (hφ : emptyCoordinate P ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()) = 1)
    (hψ : emptyCoordinate P ((r.equiv.inv ≫ ψ ≫ s.equiv.hom).f () ()) = 1) :
    Cx.Homotopic φ ψ :=
  r.compare_one s (emptyHomEquiv P) hφ hψ

end ExoticS4.Gl2.Tangle.MovieTool
