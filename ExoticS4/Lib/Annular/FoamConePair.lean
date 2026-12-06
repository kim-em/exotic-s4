module

public import ExoticS4.Lib.Annular.RepresentedCone
public import ExoticS4.Lib.Gl2.Tangle.FoamConeTrace

/-!
# Cone pairs for actual finite foam chain maps

After any dg placement, the original chain map and the inclusion into its
finite foam cone realize a localized module cone pair (X 4214–4222).
-/

public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory ComposableArrows DGCat

variable {R : Type} [CommRing R] [Invertible (2 : R)] {k : Type} [Field k]
  [Algebra k R] {P : Pigments R} {B I : Type}
  (F : I → Cx (FoamCat P k B)) {a b : I} (f : F a ⟶ F b)

local notation "D" => dgCatOn (coneFamily F f)
local notation "s" => (Sum.inr ConeExtension.shiftedSource : I ⊕ ConeExtension)
local notation "t" => (Sum.inl b : I ⊕ ConeExtension)
local notation "c" => (Sum.inr ConeExtension.cone : I ⊕ ConeExtension)
local notation "x" => (Sum.inl a : I ⊕ ConeExtension)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The image of the chain map and of the actual target inclusion realizes
both arrows of the module cone in the target of a dg placement. -/
def placedFoamConePair {E : DGCat k} (G : DGFunctor D E) :
    let M := mapConeBlocks G (coneBlocks F f)
    let Q := E.rightModuleQuasiIso.Q
    let arrow := (G.map x t).f (matrixIncl (F a) (F b) f.f)
    let closed : (E.Hom (G.obj x) (G.obj t)).d arrow = 0 :=
      (G.map x t).map_closed ((coneFamily_diff F f x t _).trans
        ((congrArg (matrixIncl _ _) (Cx.Hom.closed (k := k) f)).trans (map_zero _)))
    let deg : arrow ∈ (E.Hom (G.obj x) (G.obj t)).deg 0 0 :=
      (G.map x t).map_mem_deg (matrixIncl_homog _ _ _ _ f.deg)
    mk₂ (Q.map (yonedaArrow (C := E) (a := G.obj x) (b := G.obj t) arrow closed deg))
        (Q.map (yonedaArrow (C := E) (a := G.obj t) (b := G.obj c) M.inclY M.d_inclY M.inclY_deg)) ≅
      mk₂ (Q.map M.moduleArrow) (Q.map (Annular.moduleConeInclusion M.moduleArrow)) := by
  let u : ((D).Hom x s).V := matrixIncl _ _ (𝟙 (F a).X)
  let v : ((D).Hom s x).V := matrixIncl _ _ (𝟙 (F a).X)
  have du : ((D).Hom x s).d u = 0 := (coneFamily_diff F f x s _).trans
    ((congrArg (matrixIncl _ _) (Cx.hShift_to_d (k := k) (F a) 1)).trans (map_zero _))
  have vu : (D).compL x s x v u = (D).id x :=
    (coneFamily_comp F f x s x _ _).trans (congrArg (matrixIncl _ _) (Category.id_comp _))
  have uv : (D).compL s x s u v = (D).id s :=
    (coneFamily_comp F f s x s _ _).trans (congrArg (matrixIncl _ _) (Category.id_comp _))
  have mark : (D).compL x s t (coneBlocks F f).arrow u = matrixIncl _ _ f.f :=
    (coneFamily_comp F f x s t _ _).trans (congrArg (matrixIncl _ _) (Category.id_comp _))
  apply (mapConeBlocks G (coneBlocks F f)).yonedaConePair ((G.map x s).f u)
    ((G.map x s).map_closed du)
    ((G.map x s).map_mem_deg (matrixIncl_homog _ _ _ _ (Cx.hShift_to_deg (F a) 1)))
    ((G.map s x).f v)
  · exact (G.map_comp x s x u v).symm.trans ((congrArg (G.map x x).f vu).trans (G.map_id x))
  · exact (G.map_comp s x s v u).symm.trans ((congrArg (G.map s s).f uv).trans (G.map_id s))
  · exact (G.map_comp x s t u _).symm.trans (congrArg (G.map x t).f mark)

/-- At the ordinary specialization the images of the input matrix and
its target inclusion form the cone pair in the reduced foam category. -/
def reducedFoamConePair := placedFoamConePair F f (reduceFamily (coneFamily F f))

end ExoticS4.Gl2.Tangle.FoamCat
