/-
Shuffle of unnormalized cyclic bar tensors.
Route S K.9; F l.254–266, 562–576.
-/
module

public import ExoticS4.Lib.Strict.BarTensorShuffle
public import ExoticS4.Lib.Strict.TraceBoundary

/-!
# Cyclic bar shuffle on the internal complex

A pair of base objects fixes the two left-module bar tails. Apply the external
shuffle to those tails and include the resulting cyclic word at the paired
base object.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.GComplex

open TensorProduct

variable {k : Type} [CommRing k]

/-- Copair a two-parameter family of chain maps out of a tensor of direct sums. -/
def tensorSumLiftHom {I J : Type} (U : I → GComplex k) (V : J → GComplex k) {W : GComplex k}
    (F : ∀ i j, Hom ((U i).tensor (V j)) W) : Hom ((sum I U).tensor (sum J V)) W :=
  (sumLiftHom fun i => (sumLiftHom (F i)).comp (tensorSumRightHom (U i) V)).comp
    (tensorSumLeftHom U (sum J V))

/-- Copairing from tensor products evaluates on the two indicated summands. -/
theorem tensorSumLiftHom_incl {I J : Type} (U : I → GComplex k) (V : J → GComplex k)
    {W : GComplex k} (F : ∀ i j, Hom ((U i).tensor (V j)) W)
    (i : I) (j : J) (u : (U i).V) (v : (V j).V) :
    (tensorSumLiftHom U V F).f (sumIncl U i u ⊗ₜ[k] sumIncl V j v) = (F i j).f (u ⊗ₜ[k] v) := by
  change (sumLiftHom fun i => (sumLiftHom (F i)).comp (tensorSumRightHom (U i) V)).f
    (tensorSumLeft U (sum J V) (sumIncl U i u ⊗ₜ[k] sumIncl V j v)) = _
  rw [tensorSumLeft_incl_tmul, sumLiftHom_incl]
  change (sumLiftHom (F i)).f (tensorSumRight (U i) V (u ⊗ₜ[k] sumIncl V j v)) = _
  rw [tensorSumRight_tmul_incl, sumLiftHom_incl]

end ExoticS4.GComplex

namespace ExoticS4.Strict.Trace

open DGCat GComplex TensorProduct BarShuffle DGCat.BarEndpoint

variable {k : Type} [CommRing k] {C D : DGCat k}

variable (P : Bimodule C C) (Q : Bimodule D D)

/-- The internal chain inclusion at a fixed base object, summed over bar lengths. -/
def rawBaseHom (a : C.Obj) : Hom (barTailInternal (P.left a) a) (rawInternalComplex P) :=
  sumLiftHom fun n => (sumInclHom (rawLayerComplex P) n).comp
    (sumInclHom (fun a => barT (P.left a) n a) a)

theorem rawBaseHom_incl (a : C.Obj) (n : ℕ) (x : (barT (P.left a) n a).V) :
    (rawBaseHom P a).f (barTailIncl (P.left a) a n x) =
      sumIncl (rawLayerComplex P) n (sumIncl (fun a => barT (P.left a) n a) a x) :=
  sumLiftHom_incl (fun n => (sumInclHom (rawLayerComplex P) n).comp
    (sumInclHom (fun a => barT (P.left a) n a) a)) n x

/-- The internal cyclic shuffle for fixed lengths. -/
def rawShuffleLayer (r s : ℕ) :
    Hom ((rawLayerComplex P r).tensor (rawLayerComplex Q s)) (rawInternalComplex (P.boxtimes Q)) :=
  tensorSumLiftHom (fun a => barT (P.left a) r a) (fun b => barT (Q.left b) s b) fun a b =>
    (rawBaseHom (P.boxtimes Q) (a, b)).comp (ezInternalHom (P.left a) (Q.left b) r s a b)

/-- The cyclic shuffle preserves internal differentials and bidegrees (F l.562–576). -/
def rawShuffleInternal :
    Hom ((rawInternalComplex P).tensor (rawInternalComplex Q))
      (rawInternalComplex (P.boxtimes Q)) :=
  tensorSumLiftHom (rawLayerComplex P) (rawLayerComplex Q) (rawShuffleLayer P Q)

/-- The cyclic shuffle on tensors at specified bar lengths and base objects. -/
theorem rawShuffleInternal_incl (r s : ℕ) (a : C.Obj) (b : D.Obj)
    (x : (barT (P.left a) r a).V) (y : (barT (Q.left b) s b).V) :
    (rawShuffleInternal P Q).f
        (sumIncl (rawLayerComplex P) r (sumIncl (fun a => barT (P.left a) r a) a x) ⊗ₜ[k]
          sumIncl (rawLayerComplex Q) s (sumIncl (fun b => barT (Q.left b) s b) b y)) =
      (rawBaseHom (P.boxtimes Q) (a, b)).f
        ((ezInternalHom (P.left a) (Q.left b) r s a b).f (x ⊗ₜ[k] y)) := by
  rw [rawShuffleInternal, tensorSumLiftHom_incl, rawShuffleLayer, tensorSumLiftHom_incl]
  rfl

/-- On arbitrary tails over fixed base objects the cyclic shuffle is the usual tail shuffle. -/
theorem rawShuffleInternal_base (a : C.Obj) (b : D.Obj)
    (x : (barTailInternal (P.left a) a).V) (y : (barTailInternal (Q.left b) b).V) :
    (rawShuffleInternal P Q).f ((rawBaseHom P a).f x ⊗ₜ[k] (rawBaseHom Q b).f y) =
      (rawBaseHom (P.boxtimes Q) (a, b)).f (ezTotal (P.left a) (Q.left b) a b x y) := by
  let f := LinearMap.compr₂ (TensorProduct.mk k _ _)
    ((rawShuffleInternal P Q).f ∘ₗ TensorProduct.map (rawBaseHom P a).f (rawBaseHom Q b).f)
  let g := LinearMap.compr₂ (ezTotal (P.left a) (Q.left b) a b) (rawBaseHom (P.boxtimes Q) (a, b)).f
  suffices h : f = g from LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine GComplex.sum_ext (A := fun r => barT (P.left a) r a) fun r x' => ?_
  refine GComplex.sum_ext (A := fun s => barT (Q.left b) s b) fun s y' => ?_
  change (rawShuffleInternal P Q).f
      ((rawBaseHom P a).f (barTailIncl (P.left a) a r x') ⊗ₜ[k]
        (rawBaseHom Q b).f (barTailIncl (Q.left b) b s y')) =
    (rawBaseHom (P.boxtimes Q) (a, b)).f (ezTotal (P.left a) (Q.left b) a b
      (barTailIncl (P.left a) a r x') (barTailIncl (Q.left b) b s y'))
  rw [rawBaseHom_incl, rawBaseHom_incl, rawShuffleInternal_incl, ezTotal_incl]

open Classical in
/-- Noncyclic composition and left-action faces on the total raw cyclic tensors. -/
def rawNoncyclicTotal : RawChains P →ₗ[k] RawChains P :=
  DirectSum.toModule k ℕ (RawChains P) fun n => match n with
    | 0 => 0
    | n + 1 => (sumIncl (rawLayerComplex P) n) ∘ₗ rawNoncyclic P n

theorem rawNoncyclicTotal_incl_zero (x : RawLayer P 0) :
    rawNoncyclicTotal P (sumIncl (rawLayerComplex P) 0 x) = 0 :=
  (congrArg (rawNoncyclicTotal P)
    (lof_dec_irrel _ instDecidableEqNat 0 x)).trans (DirectSum.toModule_lof k 0 x)

theorem rawNoncyclicTotal_incl_succ (n : ℕ) (x : RawLayer P (n + 1)) :
    rawNoncyclicTotal P (sumIncl (rawLayerComplex P) (n + 1) x) =
      sumIncl (rawLayerComplex P) n (rawNoncyclic P n x) :=
  (congrArg (rawNoncyclicTotal P)
    (lof_dec_irrel _ instDecidableEqNat (n + 1) x)).trans (DirectSum.toModule_lof k (n + 1) x)

theorem rawNoncyclicTotal_base (a : C.Obj) (x : (barTailInternal (P.left a) a).V) :
    rawNoncyclicTotal P ((rawBaseHom P a).f x) =
      (rawBaseHom P a).f (barTailFace (P.left a) a x) := by
  let f := rawNoncyclicTotal P ∘ₗ (rawBaseHom P a).f
  let g := (rawBaseHom P a).f ∘ₗ barTailFace (P.left a) a
  suffices h : f = g from LinearMap.congr_fun h x
  refine GComplex.sum_ext (A := fun n => barT (P.left a) n a) fun n x' => ?_
  change rawNoncyclicTotal P ((rawBaseHom P a).f (barTailIncl (P.left a) a n x')) =
    (rawBaseHom P a).f (barTailFace (P.left a) a (barTailIncl (P.left a) a n x'))
  cases n with
  | zero => rw [rawBaseHom_incl, rawNoncyclicTotal_incl_zero, barTailFace_incl_zero, map_zero]
  | succ n =>
    rw [rawBaseHom_incl, rawNoncyclicTotal_incl_succ, rawNoncyclic_incl, barTailFace_incl_succ,
      rawBaseHom_incl]

/-- A linear map out of the raw cyclic tensors is determined by its values on each base object. -/
theorem rawBaseHom_ext {W : Type} [AddCommGroup W] [Module k W]
    {f g : RawChains P →ₗ[k] W}
    (h : ∀ a x, f ((rawBaseHom P a).f x) = g ((rawBaseHom P a).f x)) : f = g := by
  refine GComplex.sum_ext fun r x => ?_
  refine LinearMap.congr_fun
    (GComplex.sum_ext (f := f ∘ₗ sumIncl (rawLayerComplex P) r)
      (g := g ∘ₗ sumIncl (rawLayerComplex P) r) fun a v => ?_) x
  simpa only [rawBaseHom_incl, LinearMap.comp_apply] using h a (barTailIncl (P.left a) a r v)

/-- The noncyclic boundary satisfies the signed Leibniz rule for the cyclic shuffle
(F l.562–576). -/
theorem rawShuffleInternal_noncyclic (x : RawChains P) (y : RawChains Q) :
    rawNoncyclicTotal (P.boxtimes Q) ((rawShuffleInternal P Q).f (x ⊗ₜ[k] y)) =
      (rawShuffleInternal P Q).f (rawNoncyclicTotal P x ⊗ₜ[k] y) +
        (rawShuffleInternal P Q).f ((rawInternalComplex P).sgn x ⊗ₜ[k] rawNoncyclicTotal Q y) := by
  let B := LinearMap.compr₂ (TensorProduct.mk k _ _) (rawShuffleInternal P Q).f
  let f := LinearMap.compr₂ B (rawNoncyclicTotal (P.boxtimes Q))
  let g := B ∘ₗ rawNoncyclicTotal P +
    (B.flip ∘ₗ rawNoncyclicTotal Q).flip ∘ₗ (rawInternalComplex P).sgn
  suffices h : f = g from LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine rawBaseHom_ext P fun a x' => ?_
  refine rawBaseHom_ext Q fun b y' => ?_
  change rawNoncyclicTotal (P.boxtimes Q)
      ((rawShuffleInternal P Q).f ((rawBaseHom P a).f x' ⊗ₜ[k] (rawBaseHom Q b).f y')) =
    (rawShuffleInternal P Q).f
      (rawNoncyclicTotal P ((rawBaseHom P a).f x') ⊗ₜ[k] (rawBaseHom Q b).f y') +
    (rawShuffleInternal P Q).f
      ((rawInternalComplex P).sgn ((rawBaseHom P a).f x') ⊗ₜ[k]
        rawNoncyclicTotal Q ((rawBaseHom Q b).f y'))
  rw [rawShuffleInternal_base, rawNoncyclicTotal_base,
    rawNoncyclicTotal_base, rawNoncyclicTotal_base,
    ← (rawBaseHom P a).sgn_apply, rawShuffleInternal_base, rawShuffleInternal_base, ← map_add]
  exact congrArg (rawBaseHom (P.boxtimes Q) (a, b)).f (ezTotal_face (P.left a) (Q.left b) a b x' y')

end ExoticS4.Strict.Trace
