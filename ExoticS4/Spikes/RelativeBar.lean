module

public import ExoticS4.Lib.Homological.RelativeBound

/-!
# The first relative bar attachment

For a dg functor `F : C → D`, the relative length-zero target is the whole bar on
the restricted modules (X 8148–8153). In the split model of R16 a letter of the
relative cofiber consists of a shifted source arrow and a target arrow. The
attachment on a simplex with empty flanking strings has two endpoint faces and
one ordinary source-bar word. Signs use the suspended-letter convention of
`DGCat.BarFaces` (X 252–258, 3806–3810).
-/

@[expose] public section

namespace ExoticS4.Spikes.RelativeBar

open DGCat

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- In the replacement Hom `B × cone(id A)`, lifting a cone letter and then
differentiating differs from lifting its differential by the image of `-z`.
This is the source-bar term of the attachment (X 8149–8152). -/
theorem lift_differential {A B : GComplex k} (f : GComplex.Hom A B) (z : A.V) (v : B.V) :
    let lift (u : (GComplex.cone f).V) : B.V × (GComplex.cone (GComplex.Hom.id A)).V :=
      (u.2, (-u.1, 0))
    let incl (t : A.V) : B.V × (GComplex.cone (GComplex.Hom.id A)).V := (f.f t, (0, t))
    (B.d v, (GComplex.cone (GComplex.Hom.id A)).d (-z, 0)) =
      lift ((GComplex.cone f).d (z, v)) + incl (-z) := by
  simp [GComplex.Hom.id, add_right_comm]

section Words

variable (M : C.RightModule) (L : C.LeftModule)

/-- An inner word of length zero at the given object (X 252–254). -/
noncomputable def empty (a : C.Obj) (m : (M.obj a).V) (x : (L.obj a).V) :
    (barTensor M L).V :=
  barLayerIncl M L 0 (layerGen M L.obj a m x)

/-- A source arrow between its actual endpoints in the restricted bar (X 252–256). -/
noncomputable def word (a b : C.Obj) (m : (M.obj b).V) (z : (C.Hom a b).V)
    (x : (L.obj a).V) : (barTensor M L).V :=
  barLayerIncl M L 1 (layerGen M (barStep C L.obj) b m (barGen C L.obj b a z x))

/-- The differential on an empty word (X 255–256). -/
theorem d_empty (a : C.Obj) (m : (M.obj a).V) (x : (L.obj a).V) :
    (barTensor M L).d (empty M L a m x) =
      empty M L a ((M.obj a).d m) x + empty M L a ((M.obj a).sgn m) ((L.obj a).d x) := by
  exact (barTensor_d_layerIncl_zero M L _).trans
    ((congrArg (barLayerIncl M L 0) (layerW_d_gen M L.obj a m x)).trans (map_add _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- Internal and attaching faces of an inner source word (X 252–256). -/
theorem d_word (a b : C.Obj) (m : (M.obj b).V) (z : (C.Hom a b).V) (x : (L.obj a).V) :
    (barTensor M L).d (word M L a b m z x) =
      word M L a b ((M.obj b).d m) z x -
      word M L a b ((M.obj b).sgn m) ((C.Hom a b).d z) x -
      word M L a b ((M.obj b).sgn m) ((C.Hom a b).sgn z) ((L.obj a).d x) +
      (empty M L b ((M.obj b).sgn m) (L.actL a b z x) -
        empty M L a (M.actR a b ((M.obj b).sgn m) z) x) := by
  refine (barTensor_d_layerIncl_succ M L 0 _).trans ?_
  change barLayerIncl M L 1 ((layerW M (barStep C L.obj)).d _) +
    barLayerIncl M L 0 (barOuterW M L.obj (barFaceZero L) _) = _
  simp only [layerW_d_gen, barStep_d_gen, barOuterW_gen, barFaceZero_gen, barActRightL_gen,
    map_neg, map_add, empty, word, sub_eq_add_neg, add_assoc]

end Words

variable (F : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)
variable (a b : C.Obj)

/-- Lowering part of the differential at outer length one and empty flanking
strings (X 8148–8152). The shifted source coordinate stays in the full inner bar. -/
noncomputable def attach (m : (M.obj (F.obj b)).V)
    (u : (GComplex.cone (F.map a b)).V) (x : (L.obj (F.obj a)).V) :
    (barTensor (F.restrictRight M) (F.restrictLeft L)).V :=
  let T := F.restrictRight M
  let K := F.restrictLeft L
  let sm := (M.obj (F.obj b)).sgn m
  empty T K b sm (L.actL (F.obj a) (F.obj b) u.2 x) -
    empty T K a (M.actR (F.obj a) (F.obj b) sm u.2) x +
    word T K a b sm u.1 x

set_option backward.isDefEq.respectTransparency false in
/-- If the target coordinate vanishes, both end faces vanish and the shifted
source arrow contributes an entire inner word (X 253–256, 8148–8152). -/
theorem attach_source (m : (M.obj (F.obj b)).V) (z : (C.Hom a b).V)
    (x : (L.obj (F.obj a)).V) :
    attach F M L a b m (z, 0) x =
      word (F.restrictRight M) (F.restrictLeft L) a b ((M.obj (F.obj b)).sgn m) z x := by
  simp [attach, empty, LinearMap.map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The attachment anticommutes with the suspended coefficient differential,
for arbitrary dg arrows and coefficients (X 255–256, 8148–8152). -/
theorem d_attach (m : (M.obj (F.obj b)).V) (z : (C.Hom a b).V)
    (v : (D.Hom (F.obj a) (F.obj b)).V) (x : (L.obj (F.obj a)).V) :
    let U := GComplex.cone (F.map a b)
    let u : U.V := (z, v)
    let sm := (M.obj (F.obj b)).sgn m
    (barTensor (F.restrictRight M) (F.restrictLeft L)).d (attach F M L a b m u x) =
      -attach F M L a b ((M.obj (F.obj b)).d m) u x +
      attach F M L a b sm (U.d u) x +
      attach F M L a b sm (U.sgn u) ((L.obj (F.obj a)).d x) := by
  dsimp only
  rw [GComplex.cone_d_apply, GComplex.cone_sgn_apply]
  simp only [attach, map_add, map_sub, d_empty, d_word, GComplex.sgn_sgn]
  have leftFace (t) : (F.restrictLeft L).actL a b z t =
      L.actL (F.obj a) (F.obj b) ((F.map a b).f z) t := rfl
  have rightFace (t) : (F.restrictRight M).actR a b t z =
      M.actR (F.obj a) (F.obj b) t ((F.map a b).f z) := rfl
  rw [leftFace, rightFace]
  simp only [DGFunctor.restrictRight, DGFunctor.restrictLeft,
    GComplex.d_sgn, GComplex.sgn_sgn, M.d_actR, M.sgn_actR, L.d_actL, empty, word,
    LinearMap.map_add, LinearMap.map_neg, LinearMap.add_apply, LinearMap.neg_apply]
  abel

end ExoticS4.Spikes.RelativeBar
