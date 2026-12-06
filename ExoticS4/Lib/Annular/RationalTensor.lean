module

public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.CategoryTheory.Functor.Currying
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct

/-!
# Tensor products for rational cochain complexes

The projection formula of X l.3890–3896 and 4330–4332 uses the diagonal
coaction on the tensor product. The tensor in cochain complexes is the
total complex of the corresponding bicomplex.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace ExoticS4.Annular

variable {k H : Type} [Field k] [Ring H] [Bialgebra k H]

/-- The actual tensor product with diagonal coaction. -/
abbrev tensorComodule (M N : ComoduleCat.{0, 0, 0} k H) :
    ComoduleCat.{0, 0, 0} k H :=
  letI : Comodule k H (M ⊗[k] N) := Comodule.tensor k H M N
  ComoduleCat.of k H (M ⊗[k] N)

/-- Tensor two equivariant linear maps. -/
abbrev tensorComoduleMap {M N M' N' : ComoduleCat.{0, 0, 0} k H}
    (f : M ⟶ M') (g : N ⟶ N') : tensorComodule M N ⟶ tensorComodule M' N' :=
  Comodule.Hom.tensorMap f g

/-- Diagonal tensor of right comodules as a curried bifunctor. -/
def rationalTensor (k H : Type) [Field k] [Ring H] [Bialgebra k H] :
    ComoduleCat.{0, 0, 0} k H ⥤ ComoduleCat.{0, 0, 0} k H ⥤ ComoduleCat.{0, 0, 0} k H :=
  Functor.curryObj
    { obj := fun P => tensorComodule P.1 P.2
      map := fun f => tensorComoduleMap f.1 f.2
      map_id := fun _ => Comodule.Hom.tensorMap_id
      map_comp := fun f g => Comodule.Hom.tensorMap_comp f.1 g.1 f.2 g.2 }

instance (M : ComoduleCat.{0, 0, 0} k H) : ((rationalTensor k H).obj M).Additive where
  map_add := by
    intro X Y f g
    exact ComoduleCat.hom_ext k H fun m =>
      LinearMap.congr_fun (TensorProduct.map_add_right
        ((𝟙 M : M ⟶ M)).toLinearMap f.toLinearMap g.toLinearMap) m

instance : (rationalTensor k H).Additive where
  map_add := by
    intro X Y f g
    apply NatTrans.ext
    exact funext fun N => ComoduleCat.hom_ext k H fun m =>
      LinearMap.congr_fun (TensorProduct.map_add_left f.toLinearMap g.toLinearMap
        ((𝟙 N : N ⟶ N)).toLinearMap) m

end ExoticS4.Annular
