module

public import ExoticS4.Lib.Homological.DGCat
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# A labeled cylinder across a cut

The two end faces of one marked cylinder give the two length-zero positions of its
label (F l.692–701). At a product cap a boundary band appends a functor, and bending
is its right adjunction (F l.537–539, 646–651, 702–706). The geometric example
in `blueprint/spikes/R14.md` supplies the cylinder and identifies its mate.
-/

@[expose] public section

namespace ExoticS4.Spikes.BallCut

open DGCat TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- The signed length-one bar generator for moving the marked cylinder `f` from
one cap to the other (F l.214–217, 692–698). -/
noncomputable def crossingWord {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V)
    (x : (L.obj a).V) : (barTensor M L).V :=
  barLayerIncl M L 1 (layerGen M (barStep C L.obj) b ((M.obj b).sgn m)
    (barGen C L.obj b a f x))

/-- For closed inputs, the boundary of the crossing word is the difference of the
actual length-zero pairings, including their two object indices (F l.692–701). -/
theorem crossingWord_boundary {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V)
    (x : (L.obj a).V) (hm : (M.obj b).d m = 0) (hf : (C.Hom a b).d f = 0)
    (hx : (L.obj a).d x = 0) :
    (barTensor M L).d (crossingWord M L m f x) =
      (barPair M L b).f (m ⊗ₜ[k] L.actL a b f x) -
        (barPair M L a).f (M.actR a b m f ⊗ₜ[k] x) := by
  refine (barTensor_d_layerIncl_succ M L 0 _).trans ?_
  change barLayerIncl M L 1 ((layerW M (barStep C L.obj)).d _) +
    barLayerIncl M L 0 (barOuterW M L.obj (barFaceZero L) _) =
    barLayerIncl M L 0 (layerGen M L.obj b m (L.actL a b f x)) -
      barLayerIncl M L 0 (layerGen M L.obj a (M.actR a b m f) x)
  simp only [layerW_d_gen, GComplex.d_sgn, hm, map_zero, neg_zero, LinearMap.zero_apply,
    GComplex.sgn_sgn, barStep_d_gen, hf, hx, sub_self, add_zero, barOuterW_gen,
    barFaceZero_gen, barActRightL_gen]
  exact (congrArg₂ (· + ·) (map_zero (barLayerIncl M L 1)) (map_sub (barLayerIncl M L 0) _ _)).trans
    (zero_add _)

open CategoryTheory

/-- After product-kernel contraction, bending the appended cylinder sends the
four-ended representative to the cylinder followed by the cup unit (F l.646–651,
702–706). Apply to the dot on the through strand of the example. -/
theorem mate_appended {P Q : Type*} [Category P] [Category Q] {F : P ⥤ Q} {G : Q ⥤ P}
    (adj : F ⊣ G) {u v : P} (f : u ⟶ v) :
    adj.homEquiv u (F.obj v) (F.map f) = f ≫ adj.unit.app v := by
  simp [Adjunction.homEquiv_apply]

end ExoticS4.Spikes.BallCut
