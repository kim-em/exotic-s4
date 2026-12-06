/-
Compatibility of the two-sided bar shuffle with product-seam exchange.
Route S K.9; F l.427–438, 562–576.
-/
module

public import ExoticS4.Lib.Strict.BarShuffleSymmetry

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

open BarShuffle GComplex TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k}
variable (M : C.RightModule) (N : D.RightModule) (L : C.LeftModule) (K : D.LeftModule)

/-- Reorder the coordinates of a simultaneous product seam in a two-sided bar. -/
def barTensorSwap :
    GComplex.Hom (barTensor (M.boxtimes N) (L.boxtimes K))
      (barTensor (N.boxtimes M) (K.boxtimes L)) :=
  (braid C D).pushBarTensor (M.boxtimesBraid N) (L.boxtimesBraid K)

private theorem pushBarTensor_id_of_app {E : DGCat k} (M : E.RightModule) (L : E.LeftModule)
    {F : DGFunctor E E} (hF : F = DGFunctor.id E)
    (φ : M.Hom (F.restrictRight M)) (ψ : L.Hom (F.restrictLeft L))
    (hφ : ∀ a, HEq (φ.app a) (GComplex.Hom.id (M.obj a)))
    (hψ : ∀ a, HEq (ψ.app a) (GComplex.Hom.id (L.obj a)))
    (z : (barTensor M L).V) : (F.pushBarTensor φ ψ).f z = z := by
  subst F
  have hR : φ = DGFunctor.idRightHom M := by
    cases φ
    unfold DGFunctor.idRightHom
    congr 1
    exact funext fun a => eq_of_heq (hφ a)
  have hL : ψ = DGFunctor.idLeftHom L := by
    cases ψ
    unfold DGFunctor.idLeftHom
    congr 1
    exact funext fun a => eq_of_heq (hψ a)
  rw [hR, hL]
  exact DGFunctor.pushBarTensor_id M L z

/-- Swapping the two seams twice is the identity on the entire relative Hom complex. -/
@[simp] theorem barTensorSwap_cancel :
    (barTensorSwap N M K L).comp (barTensorSwap M N L K) = GComplex.Hom.id _ := by
  refine GComplex.Hom.ext (LinearMap.ext fun z => ?_)
  refine (DGFunctor.pushBarTensor_comp (braid C D) (braid D C)
    (M.boxtimesBraid N) (N.boxtimesBraid M) (L.boxtimesBraid K) (K.boxtimesBraid L) z).trans ?_
  exact pushBarTensor_id_of_app (M.boxtimes N) (L.boxtimes K) (braid_cancel C D) _ _
    (fun a => heq_of_eq (koszulHom_cancel (M.obj a.1) (N.obj a.2)))
    (fun a => heq_of_eq (koszulHom_cancel (L.obj a.1) (K.obj a.2))) z

set_option maxHeartbeats 1000000 in
-- The proof compares four homogeneous coefficient and tail factors.
/-- Swapping product seam coordinates commutes with the two-sided shuffle, including
all the signs used in relative dg composition (F l.562–576). -/
theorem barTensorShuffle_braid :
    (barTensorSwap M N L K).comp (barTensorShuffle M N L K) =
      (barTensorShuffle N M K L).comp (koszulHom (barTensor M L) (barTensor N K)) := by
  let U := barTensor M L
  let V := barTensor N K
  let lhs := (barTensorSwap M N L K).f ∘ₗ (barTensorShuffle M N L K).f
  let rhs := (barTensorShuffle N M K L).f ∘ₗ koszul U V
  refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
  let f := lhs ∘ₗ (TensorProduct.mk k U.V V.V).flip y
  let g := rhs ∘ₗ (TensorProduct.mk k U.V V.V).flip y
  suffices h : f = g from LinearMap.congr_fun h x
  refine barSum_embed_ext (M := M) (L := L) fun a m u hm qm hu qu hm_mem hu_mem => ?_
  let f' := lhs ∘ₗ TensorProduct.mk k U.V V.V (barTailEmbed M L a m u)
  let g' := rhs ∘ₗ TensorProduct.mk k U.V V.V (barTailEmbed M L a m u)
  suffices h : f' = g' from LinearMap.congr_fun h y
  refine barSum_embed_ext (M := N) (L := K) fun b n v hn qn hv qv hn_mem hv_mem => ?_
  have hU : barTailEmbed M L a m u ∈ U.deg (hm + hu) (qm + qu) :=
    (barTailEmbedHom M L a).deg_le _ _ (tmul_mem_tensorDeg _ _ hm_mem hu_mem rfl rfl)
  have hV : barTailEmbed N K b n v ∈ V.deg (hn + hv) (qn + qv) :=
    (barTailEmbedHom N K b).deg_le _ _ (tmul_mem_tensorDeg _ _ hn_mem hv_mem rfl rfl)
  change ((braid C D).pushBarTensor (M.boxtimesBraid N) (L.boxtimesBraid K)).f
      ((barShuffleInternal M N L K).f (barTailEmbed M L a m u ⊗ₜ[k] barTailEmbed N K b n v)) =
    (barShuffleInternal N M K L).f (koszul U V
      (barTailEmbed M L a m u ⊗ₜ[k] barTailEmbed N K b n v))
  have hCoeff : ((M.boxtimesBraid N).app (a, b)).f (m ⊗ₜ[k] n) =
      (Int.negOnePow (hm * hn) : ℤ) • (n ⊗ₜ[k] m) :=
    koszul_tmul (M.obj a) (N.obj b) hm_mem hn_mem
  rw [koszul_tmul U V hU hV, map_zsmul,
    barShuffleInternal_embed M N L K a b m v hu_mem hn_mem,
    barShuffleInternal_embed N M K L b a n u hv_mem hm_mem, map_zsmul]
  erw [DGFunctor.pushBarTensor_embed (braid C D) (M.boxtimesBraid N) (L.boxtimesBraid K),
    hCoeff, pushTail_ez_braid L K a b hu_mem hv_mem]
  let e := barTailEmbed (N.boxtimes M) (K.boxtimes L) (b, a)
  let z := ezTotal K L b a v u
  change (Int.negOnePow (hu * hn) : ℤ) •
      e ((Int.negOnePow (hm * hn) : ℤ) • (n ⊗ₜ[k] m)) ((Int.negOnePow (hu * hv) : ℤ) • z) =
    (Int.negOnePow ((hm + hu) * (hn + hv)) : ℤ) • (Int.negOnePow (hv * hm) : ℤ) • e (n ⊗ₜ[k] m) z
  rw [show e ((Int.negOnePow (hm * hn) : ℤ) • (n ⊗ₜ[k] m))
      ((Int.negOnePow (hu * hv) : ℤ) • z) =
        (Int.negOnePow (hm * hn) : ℤ) • (Int.negOnePow (hu * hv) : ℤ) • e (n ⊗ₜ[k] m) z from
      (map_zsmul (e.flip ((Int.negOnePow (hu * hv) : ℤ) • z)) _ _).trans
        (congrArg ((Int.negOnePow (hm * hn) : ℤ) • ·) (map_zsmul (e (n ⊗ₜ[k] m)) _ _))]
  simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  exact congrArg (· • _) (negOnePow_congr_even' _ _ (-hm * hv) (by ring))

end ExoticS4.DGCat
