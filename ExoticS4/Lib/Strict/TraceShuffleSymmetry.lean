/-
Symmetry of the normalized cyclic shuffle under exchange of seam factors.
Route S K.9; F l.427–438, 562–576 and 661–662.
-/
module

public import ExoticS4.Lib.Strict.BarShuffleSymmetry
public import ExoticS4.Lib.Strict.TraceShuffleCoherence

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open DGCat GComplex TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k}
variable (P : Bimodule C C) (Q : Bimodule D D)

private theorem rawShuffle_braid :
    (pushRawInternal (P.boxtimesBraid Q)).f ∘ₗ (rawShuffleInternal P Q).f =
      (rawShuffleInternal Q P).f ∘ₗ koszul (rawInternalComplex P) (rawInternalComplex Q) := by
  let lhs := (pushRawInternal (P.boxtimesBraid Q)).f ∘ₗ (rawShuffleInternal P Q).f
  let rhs := (rawShuffleInternal Q P).f ∘ₗ koszul (rawInternalComplex P) (rawInternalComplex Q)
  refine TensorProduct.ext' fun x y => ?_
  let f := lhs ∘ₗ (TensorProduct.mk k (RawChains P) (RawChains Q)).flip y
  let g := rhs ∘ₗ (TensorProduct.mk k (RawChains P) (RawChains Q)).flip y
  suffices h : f = g from LinearMap.congr_fun h x
  refine rawBaseHom_ext P fun a u => ?_
  let f' := lhs ∘ₗ TensorProduct.mk k (RawChains P) (RawChains Q) ((rawBaseHom P a).f u)
  let g' := rhs ∘ₗ TensorProduct.mk k (RawChains P) (RawChains Q) ((rawBaseHom P a).f u)
  suffices h : f' = g' from LinearMap.congr_fun h y
  refine rawBaseHom_ext Q fun b v => ?_
  let U := barTailInternal (P.left a) a
  let V := barTailInternal (Q.left b) b
  let T := TensorProduct.map (rawBaseHom P a).f (rawBaseHom Q b).f
  have h : lhs ∘ₗ T = rhs ∘ₗ T := by
    refine tensor_hom_ext U V fun hu qu hv qv u' v' hU hV => ?_
    change (pushRawInternal (P.boxtimesBraid Q)).f ((rawShuffleInternal P Q).f
        ((rawBaseHom P a).f u' ⊗ₜ[k] (rawBaseHom Q b).f v')) =
      (rawShuffleInternal Q P).f (koszul (rawInternalComplex P) (rawInternalComplex Q)
        ((rawBaseHom P a).f u' ⊗ₜ[k] (rawBaseHom Q b).f v'))
    rw [koszul_tmul _ _ ((rawBaseHom P a).deg_le hu qu hU) ((rawBaseHom Q b).deg_le hv qv hV),
      map_zsmul, rawShuffleInternal_base, rawShuffleInternal_base, pushRawInternal_base]
    let ι := (rawBaseHom (Q.boxtimes P) (b, a)).f
    exact (congrArg ι (pushTail_ez_braid (P.left a) (Q.left b) a b hU hV)).trans (map_zsmul ι _ _)
  exact (LinearMap.congr_fun h (u ⊗ₜ[k] v))

/-- The normalized cyclic shuffle commutes with seam exchange and the Koszul symmetry
of the two entire trace complexes, in every bar length (F l.562–576 and 661–662). -/
theorem shuffle_braid :
    (swapSeams P Q).comp (shuffle P Q) =
      (shuffle Q P).comp (koszulHom (complex P) (complex Q)) := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
  obtain ⟨u, rfl⟩ := normalize_surjective P x
  obtain ⟨v, rfl⟩ := normalize_surjective Q y
  change pushNormalized (P.boxtimesBraid Q)
      ((shuffleInternal P Q).f (normalize P u ⊗ₜ[k] normalize Q v)) =
    (shuffleInternal Q P).f (koszul (complex P) (complex Q) (normalize P u ⊗ₜ[k] normalize Q v))
  rw [shuffleInternal_normalize, pushNormalized_normalize]
  have hraw := LinearMap.congr_fun (rawShuffle_braid P Q) (u ⊗ₜ[k] v)
  have hnorm : (shuffleInternal Q P).f ∘ₗ TensorProduct.map (normalize Q) (normalize P) =
      normalize (Q.boxtimes P) ∘ₗ (rawShuffleInternal Q P).f :=
    TensorProduct.ext' (shuffleInternal_normalize Q P)
  have hkoszul : TensorProduct.map (normalize Q) (normalize P)
      (koszul (rawInternalComplex P) (rawInternalComplex Q) (u ⊗ₜ[k] v)) =
        koszul (complex P) (complex Q) (normalize P u ⊗ₜ[k] normalize Q v) :=
    (LinearMap.congr_fun (koszul_natural (normalizeChainHom P) (normalizeChainHom Q))
      (u ⊗ₜ[k] v)).symm
  exact (congrArg (normalize (Q.boxtimes P)) hraw).trans
    ((LinearMap.congr_fun hnorm _).symm.trans (congrArg (shuffleInternal Q P).f hkoszul))

end ExoticS4.Strict.Trace
