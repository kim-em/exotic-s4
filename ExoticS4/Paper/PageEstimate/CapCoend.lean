module

public import ExoticS4.Lib.Homological.GComplexInverse
public import ExoticS4.Lib.Strict.Adjunction
public import ExoticS4.Lib.Strict.BarRightUnit

/-! # The adjoint reading of a thickened page cap -/

@[expose] public noncomputable section

namespace ExoticS4.PageCalculation

open DGCat Strict
open scoped TensorProduct

variable {k : Type} [Field k] {D P Q : DGCat k}

/-- The left bank Hom in (11.2), as a kernel carrying the left exterior
action (X l.6822–6825). -/
abbrev capBank (i : D.DGFunctor P) : Bimodule P D :=
  (Bimodule.diagonal P).restrictTarget i

/-- The derived integral in (11.2), with the two exterior actions retained
before annular balancing (X l.6822–6831). -/
abbrev capCoend (i : D.DGFunctor P) (j : D.DGFunctor Q) : Bimodule P Q :=
  (capBank i).tensor (Bimodule.ofFunctor j)

/-- Co-Yoneda on the cap after the normalized mate has been taken (X l.6824–6831). -/
def capCoendAugmentation (i : D.DGFunctor P) (r : Q.DGFunctor D) :
    ((capBank i).tensor ((Bimodule.diagonal D).restrictTarget r)).Hom
      ((capBank i).restrictTarget r) where
  app x y := Bimodule.rightUnit (capBank i) x (r.obj y)
  natural_right a b y u f := by
    change (Bimodule.rightUnit (capBank i) a (r.obj y)).f
        (TensorProduct.lift ((capBank i).barActR ((Bimodule.diagonal D).right (r.obj y)) a b)
          (u ⊗ₜ[k] f)) = _
    erw [TensorProduct.lift.tmul]
    exact Bimodule.rightUnit_natural_right (capBank i) a b (r.obj y) u f
  natural_left x a b g u := by
    change (Bimodule.rightUnit (capBank i) x (r.obj b)).f
        (TensorProduct.lift ((capBank i).barActL ((Bimodule.diagonal D).restrictTarget r) x a b)
          (g ⊗ₜ[k] u)) = _
    erw [TensorProduct.lift.tmul]
    exact Bimodule.rightUnit_natural_left (capBank i) x (r.obj a) (r.obj b)
      ((r.map a b).f g) u

/-- A normalized adjunction on the page placements identifies the cap coend
with `Hom_P(x, i (r y))` by the mate and co-Yoneda (X l.5811–5817, l.6822–6831).
This map has both exterior actions before descending along the collar balance. -/
def capCoendComparison (i : D.DGFunctor P) {j : D.DGFunctor Q} {r : Q.DGFunctor D}
    (adj : NormalizedAdjunction j r) :
    (capCoend i j).Hom ((capBank i).restrictTarget r) :=
  (capCoendAugmentation i r).comp
    ((Bimodule.Hom.id (capBank i)).tensor adj.mateKernel)

/-- The mate cancellation on all bar lengths and co-Yoneda make (11.2)
an objectwise quasi-isomorphism (X l.6822–6825). -/
theorem capCoendComparison_quasiIso (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj) (y : Q.Obj) :
    ((capCoendComparison i adj).app x y).QuasiIso := by
  let M := (Bimodule.Hom.id (capBank i)).tensor adj.mateKernel
  have hm : (M.app x y).QuasiIso :=
    (M.app x y).quasiIso_of_bijective
      ⟨Function.LeftInverse.injective (adj.leftBar_unmate_mate (capBank i) x y),
        Function.RightInverse.surjective (adj.leftBar_mate_unmate (capBank i) x y)⟩
  have hc := Bimodule.rightUnitHom_quasiIso (capBank i) x (r.obj y)
  have he : ((capCoendComparison i adj).app x y).mapH =
      ((Bimodule.rightUnitHom (capBank i)).app x (r.obj y)).mapH ∘ₗ (M.app x y).mapH :=
    LinearMap.ext (GComplex.Hom.mapH_comp _ _)
  change Function.Bijective _
  rw [he]
  exact hc.comp hm

/-- The length-zero entry in (11.2) maps by the mate of its right-bank arrow,
then composition on the left bank (X l.6822–6831, l.6860–6866). -/
theorem capCoendComparison_pair (i : D.DGFunctor P) {j : D.DGFunctor Q} {r : Q.DGFunctor D}
    (adj : NormalizedAdjunction j r) (x : P.Obj) (y : Q.Obj) (a : D.Obj)
    (g : (Q.Hom (j.obj a) y).V) (f : (P.Hom x (i.obj a)).V) :
    ((capCoendComparison i adj).app x y).f
        ((barPair ((Bimodule.ofFunctor j).right y) ((capBank i).left x) a).f (g ⊗ₜ[k] f)) =
      P.compL x (i.obj a) (i.obj (r.obj y))
        ((i.map a (r.obj y)).f ((adj.mateKernel.app a y).f g)) f := by
  exact (congrArg ((Bimodule.rightUnit (capBank i) x (r.obj y)).f)
      (Bimodule.tensorMap_pair (Bimodule.Hom.id (capBank i)) adj.mateKernel x y a g f)).trans
    (Bimodule.rightUnitHom_pair (capBank i) x (r.obj y) a ((adj.mateKernel.app a y).f g) f)

end ExoticS4.PageCalculation
