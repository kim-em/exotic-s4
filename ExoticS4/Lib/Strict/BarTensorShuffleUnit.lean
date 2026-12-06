/-
Unit formulas for the two-sided dg bar shuffle.
Route S K.9; F l.254–266, 569–574.
-/
module

public import ExoticS4.Lib.Strict.BarTensorShuffle
public import ExoticS4.Lib.Strict.BarShuffleUnit

/-! # BarTensorShuffleUnit

A shuffle with a closed length-zero pair is the bar pushforward along a coordinate embedding.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k]

/-- A fixed bidegree-`(0,0)` cycle in the first right module gives a map along the second
coordinate embedding (F l.569–574). -/
def inlBoxtimesRightHom {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (a : C.Obj) (m : (M.obj a).V) (hm_deg : m ∈ (M.obj a).deg 0 0) (hm_d : (M.obj a).d m = 0) :
    N.Hom ((inlFunctor C D a).restrictRight (M.boxtimes N)) where
  app b := {
    f := TensorProduct.mk k (M.obj a).V (N.obj b).V m
    comm := LinearMap.ext fun n => by
      change m ⊗ₜ[k] (N.obj b).d n = ((M.obj a).tensor (N.obj b)).d (m ⊗ₜ[k] n)
      rw [GComplex.tensor_d_tmul, hm_d, zero_tmul, zero_add,
        (M.obj a).sgn_deg 0 0 m hm_deg, Int.negOnePow_zero, Units.val_one, one_smul]
    deg_le := fun h q _ hn => GComplex.tmul_mem_tensorDeg _ _ hm_deg hn (zero_add h) (zero_add q)
  }
  natural b c f n := by
    let l := TensorProduct.mk k (M.obj a).V (N.obj b).V m ∘ₗ (N.act b c).f
    let r := (boxtimesRightActHom M N (a, b) (a, c)).f ∘ₗ
      TensorProduct.map (TensorProduct.mk k (M.obj a).V (N.obj c).V m) (inlIdHom C D a b c).f
    suffices h : l = r from LinearMap.congr_fun h (n ⊗ₜ[k] f)
    refine GComplex.tensor_hom_ext (N.obj c) (D.Hom b c) fun hn qn _ _ n' f' hn' _ => ?_
    change m ⊗ₜ[k] N.actR b c n' f' =
      (boxtimesRightActHom M N (a, b) (a, c)).f ((m ⊗ₜ[k] n') ⊗ₜ[k] (C.id a ⊗ₜ[k] f'))
    refine Eq.symm ((boxtimesRightActHom_tmul M N (a, b) (a, c) m f' hn' (C.id_deg a)).trans ?_)
    simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, M.act_id]
    rfl

/-- A fixed bidegree-`(0,0)` cycle in the second right module gives a map along the first
coordinate embedding (F l.569–574). -/
def inrBoxtimesRightHom {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (b : D.Obj) (n : (N.obj b).V) (hn_deg : n ∈ (N.obj b).deg 0 0) (hn_d : (N.obj b).d n = 0) :
    M.Hom ((inrFunctor C D b).restrictRight (M.boxtimes N)) where
  app a := {
    f := (TensorProduct.mk k (M.obj a).V (N.obj b).V).flip n
    comm := LinearMap.ext fun m => by
      change (M.obj a).d m ⊗ₜ[k] n = ((M.obj a).tensor (N.obj b)).d (m ⊗ₜ[k] n)
      rw [GComplex.tensor_d_tmul, hn_d, tmul_zero, add_zero]
    deg_le := fun h q _ hm => GComplex.tmul_mem_tensorDeg _ _ hm hn_deg (add_zero h) (add_zero q)
  }
  natural a c f m := by
    let l := (TensorProduct.mk k (M.obj a).V (N.obj b).V).flip n ∘ₗ (M.act a c).f
    let r := (boxtimesRightActHom M N (a, b) (c, b)).f ∘ₗ
      TensorProduct.map ((TensorProduct.mk k (M.obj c).V (N.obj b).V).flip n)
        (inrIdHom C D a c b).f
    suffices h : l = r from LinearMap.congr_fun h (m ⊗ₜ[k] f)
    refine GComplex.tensor_hom_ext (M.obj c) (C.Hom a c) fun _ _ hf qf m' f' _ hf' => ?_
    change M.actR a c m' f' ⊗ₜ[k] n =
      (boxtimesRightActHom M N (a, b) (c, b)).f ((m' ⊗ₜ[k] n) ⊗ₜ[k] (f' ⊗ₜ[k] D.id b))
    refine Eq.symm ((boxtimesRightActHom_tmul M N (a, b) (c, b) m' (D.id b) hn_deg hf').trans ?_)
    simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, N.act_id]
    rfl

/-- Shuffling with a length-zero cycle in the second argument is pushforward along the
first coordinate embedding (F l.569–574). -/
theorem barTensorShuffle_unitRight {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (b : D.Obj)
    (n : (N.obj b).V) (y : (K.obj b).V)
    (hn_deg : n ∈ (N.obj b).deg 0 0) (hn_d : (N.obj b).d n = 0)
    (hy_deg : y ∈ (K.obj b).deg 0 0) (hy_d : (K.obj b).d y = 0) (z : (barTensor M L).V) :
    (barTensorShuffle M N L K).f (z ⊗ₜ[k] (barPair N K b).f (n ⊗ₜ[k] y)) =
      ((inrFunctor C D b).pushBarTensor (inrBoxtimesRightHom M N b n hn_deg hn_d)
        (inrBoxtimesLeftHom L K b y hy_deg hy_d)).f z := by
  let φ := inrBoxtimesRightHom M N b n hn_deg hn_d
  let ψ := inrBoxtimesLeftHom L K b y hy_deg hy_d
  let v := (barPair N K b).f (n ⊗ₜ[k] y)
  let f := (barTensorShuffle M N L K).f ∘ₗ
    (TensorProduct.mk k (barTensor M L).V (barTensor N K).V).flip v
  let g := ((inrFunctor C D b).pushBarTensor φ ψ).f
  suffices h : f = g from LinearMap.congr_fun h z
  refine barTensor_ext (M := M) (L := L) fun r w => ?_
  refine LinearMap.congr_fun (layerW_ext (M := M) (W := barT L r)
    (f := f ∘ₗ barLayerIncl M L r) (g := g ∘ₗ barLayerIncl M L r)
    fun a m x => ?_) w
  let f' := f ∘ₗ barLayerIncl M L r ∘ₗ layerGen M (barT L r) a m
  let g' := g ∘ₗ barLayerIncl M L r ∘ₗ layerGen M (barT L r) a m
  suffices h : f' = g' from LinearMap.congr_fun h x
  refine (barT L r a).hom_ext fun hx qx x' hx_mem => ?_
  change (barShuffleInternal M N L K).f (barLayerIncl M L r (layerGen M (barT L r) a m x') ⊗ₜ[k]
      barLayerIncl N K 0 (layerGen N (barT K 0) b n y)) =
    ((inrFunctor C D b).pushBarTensor φ ψ).f (barLayerIncl M L r (layerGen M (barT L r) a m x'))
  rw [barLayerIncl_eq M L, barLayerIncl_eq N K,
    barShuffleInternal_gen M N L K r 0 a b m y hx_mem hn_deg, mul_zero, Int.negOnePow_zero,
    Units.val_one, one_smul, ezTotal_incl, ezInternal_zero_right L K b y hy_deg hy_d,
    barTailEmbedHom_tmul, ← barLayerIncl_eq M L, DGFunctor.pushBarTensor_incl,
    DGFunctor.pushBarLayer_gen, barLayerIncl_eq]
  rfl

/-- Shuffling with a length-zero cycle in the first argument is pushforward along the
second coordinate embedding (F l.569–574). -/
theorem barTensorShuffle_unitLeft {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (a : C.Obj)
    (m : (M.obj a).V) (x : (L.obj a).V)
    (hm_deg : m ∈ (M.obj a).deg 0 0) (hm_d : (M.obj a).d m = 0)
    (hx_deg : x ∈ (L.obj a).deg 0 0) (hx_d : (L.obj a).d x = 0) (z : (barTensor N K).V) :
    (barTensorShuffle M N L K).f ((barPair M L a).f (m ⊗ₜ[k] x) ⊗ₜ[k] z) =
      ((inlFunctor C D a).pushBarTensor (inlBoxtimesRightHom M N a m hm_deg hm_d)
        (inlBoxtimesLeftHom L K a x hx_deg hx_d)).f z := by
  let φ := inlBoxtimesRightHom M N a m hm_deg hm_d
  let ψ := inlBoxtimesLeftHom L K a x hx_deg hx_d
  let u := (barPair M L a).f (m ⊗ₜ[k] x)
  let f := (barTensorShuffle M N L K).f ∘ₗ
    TensorProduct.mk k (barTensor M L).V (barTensor N K).V u
  let g := ((inlFunctor C D a).pushBarTensor φ ψ).f
  suffices h : f = g from LinearMap.congr_fun h z
  refine barTensor_ext (M := N) (L := K) fun r w => ?_
  refine LinearMap.congr_fun (layerW_ext (M := N) (W := barT K r)
    (f := f ∘ₗ barLayerIncl N K r) (g := g ∘ₗ barLayerIncl N K r)
    fun b n y => ?_) w
  let f' := f ∘ₗ barLayerIncl N K r ∘ₗ (layerGen N (barT K r) b).flip y
  let g' := g ∘ₗ barLayerIncl N K r ∘ₗ (layerGen N (barT K r) b).flip y
  suffices h : f' = g' from LinearMap.congr_fun h n
  refine (N.obj b).hom_ext fun hn qn n' hn_mem => ?_
  change (barShuffleInternal M N L K).f (barLayerIncl M L 0 (layerGen M (barT L 0) a m x) ⊗ₜ[k]
      barLayerIncl N K r (layerGen N (barT K r) b n' y)) =
    ((inlFunctor C D a).pushBarTensor φ ψ).f (barLayerIncl N K r (layerGen N (barT K r) b n' y))
  rw [barLayerIncl_eq M L, barLayerIncl_eq N K,
    barShuffleInternal_gen M N L K 0 r a b m y hx_deg hn_mem, zero_mul, Int.negOnePow_zero,
    Units.val_one, one_smul, ezTotal_incl, ezInternal_zero_left L K a x hx_deg hx_d,
    barTailEmbedHom_tmul, ← barLayerIncl_eq N K, DGFunctor.pushBarTensor_incl,
    DGFunctor.pushBarLayer_gen, barLayerIncl_eq]
  rfl

end ExoticS4.DGCat
