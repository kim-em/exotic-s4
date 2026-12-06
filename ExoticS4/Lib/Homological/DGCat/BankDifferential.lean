module

public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import ExoticS4.Lib.Homological.DGCat.BarMap

/-!
# The two-sided crossing with nonclosed inputs

The open coend of F 554–576 has two absorption faces before taking
cohomology. A cone inclusion of F 2587–2601 can be its suspended letter,
so the internal differential of that letter must be kept as well.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- Total boundary of the signed crossing word, allowing nonclosed arrows
on all three factors. The two absorptions have different middle objects.
The three remaining terms retain the suspension and the two Koszul parity
operators (F 203–217, 554–576). -/
theorem crossingWord_d {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V)
    (x : (L.obj a).V) :
    (barTensor M L).d (crossingWord M L m f x) =
      ((barPair M L b).f (m ⊗ₜ[k] L.actL a b f x) -
        (barPair M L a).f (M.actR a b m f ⊗ₜ[k] x)) -
      crossingWord M L ((M.obj b).d m) f x -
      crossingWord M L ((M.obj b).sgn m) ((C.Hom a b).d f) x -
      crossingWord M L ((M.obj b).sgn m) ((C.Hom a b).sgn f) ((L.obj a).d x) := by
  refine (barTensor_d_layerIncl_succ M L 0 _).trans ?_
  change barLayerIncl M L 1 ((layerW M (barStep C L.obj)).d _) +
    barLayerIncl M L 0 (barOuterW M L.obj (barFaceZero L) _) = _
  simp only [crossingWord, layerW_d_gen, GComplex.d_sgn, GComplex.sgn_sgn, barStep_d_gen,
    barOuterW_gen, barFaceZero_gen, barActRightL_gen, barPair_tmul, map_add, map_sub, map_neg,
    LinearMap.neg_apply]
  abel

/-- Closed bank coefficients leave precisely the internal boundary of the
middle letter in addition to the two stacks (F 554–576, 2587–2601). -/
theorem crossingWord_d_closed_ends {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V)
    (x : (L.obj a).V) (hm : (M.obj b).d m = 0) (hx : (L.obj a).d x = 0) :
    (barTensor M L).d (crossingWord M L m f x) =
      (barPair M L b).f (m ⊗ₜ[k] L.actL a b f x) -
        (barPair M L a).f (M.actR a b m f ⊗ₜ[k] x) -
        crossingWord M L ((M.obj b).sgn m) ((C.Hom a b).d f) x := by
  rw [crossingWord_d, hm, hx]
  simp only [crossingWord, map_zero, LinearMap.zero_apply, sub_zero]

end ExoticS4.DGCat
