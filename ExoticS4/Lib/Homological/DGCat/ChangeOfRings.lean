/-
The representable comparison used in change of rings (paper X l.3806–3810, 8147–8151).
-/
module

public import ExoticS4.Lib.Strict.BarRightAction

/-!
# The representable half of change of rings

For a dg functor `F : C → D`, the functor bimodule `D(F -, -)` of K.0
identifies its right tensor action with restriction of right modules.
This file proves that comparison naturally in all arrows, over any
commutative ring. Bar reassociation is a separate K.0 obligation.
-/

@[expose] public section

namespace ExoticS4.DGCat

open TensorProduct Strict

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- The co-Yoneda augmentation commutes with precomposition by arbitrary arrows,
including arrows of nonzero differential or bidegree (X l.3806–3810). -/
theorem yonedaAug_precomp (M : C.RightModule) (a b : C.Obj)
    (f : (C.Hom a b).V) (x : (barTensor M (C.yoneda b)).V) :
    (yonedaAug M a).f
      (barMapV false M (L := C.yoneda b) (L' := C.yoneda a)
        (fun c => (C.compL a b c).flip f) x) =
      M.actR a b ((yonedaAug M b).f x) f := by
  suffices h : (yonedaAug M a).f ∘ₗ
      barMapV false M (L := C.yoneda b) (L' := C.yoneda a)
        (fun c => (C.compL a b c).flip f) =
      (M.actR a b).flip f ∘ₗ (yonedaAug M b).f from LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  simp only [LinearMap.comp_apply, barMapV_incl, yonedaAug, yonedaAugV_incl]
  cases s <;> simp only [yonedaAugLayer, LinearMap.zero_apply, map_zero]
  suffices h : yonedaAug0 M a ∘ₗ
      mapLayerW false M (fun c => (C.compL a b c).flip f) =
      (M.actR a b).flip f ∘ₗ yonedaAug0 M b from LinearMap.congr_fun h y
  refine layerW_ext fun c m g => ?_
  exact (congrArg (yonedaAug0 M a)
    (mapLayerW_gen false M (fun c => (C.compL a b c).flip f) c m g)).trans
      ((yonedaAug0_gen M a c m (C.compL a b c g f)).trans
        ((M.actR_actR a b c f g m).symm.trans
          (congrArg (fun z => M.actR a b z f) (yonedaAug0_gen M b c m g).symm)))

/-- Tensoring with the functor bimodule is naturally quasi-isomorphic to
restriction of right modules (change-of-rings input, X l.3806–3810). -/
noncomputable def DGFunctor.tensorRightAug (F : DGFunctor C D) (M : D.RightModule) :
    ((Bimodule.ofFunctor F).tensorRight M).Hom (F.restrictRight M) where
  app c := yonedaAug M (F.obj c)
  natural a b f x := by
    exact yonedaAug_precomp M (F.obj a) (F.obj b) ((F.map a b).f f) x

/-- The natural representable comparison is an objectwise quasi-isomorphism,
without a field or object-surjectivity hypothesis (X l.3806–3810). -/
theorem DGFunctor.tensorRightAug_quasiIso (F : DGFunctor C D) (M : D.RightModule)
    (c : C.Obj) : ((F.tensorRightAug M).app c).QuasiIso :=
  yonedaAug_quasiIso M (F.obj c)

/-- On the actual length-zero generators, the comparison is the right action
(X l.8147–8151). -/
theorem DGFunctor.tensorRightAug_pair (F : DGFunctor C D) (M : D.RightModule)
    (c : C.Obj) (d : D.Obj) (m : (M.obj d).V) (f : (D.Hom (F.obj c) d).V) :
    ((F.tensorRightAug M).app c).f
      ((barPair M ((Bimodule.ofFunctor F).left c) d).f (m ⊗ₜ f)) =
      M.actR (F.obj c) d m f := by
  exact (yonedaAugV_incl M (F.obj c) 0 _).trans
    (yonedaAug0_gen M (F.obj c) d m f)

/-- The functor bimodule tensor preserves precisely the objectwise lower bounds
of restriction; this is the representable input to III.1 (X l.3806–3810). -/
theorem DGFunctor.tensorRight_cohGE_iff (F : DGFunctor C D) (M : D.RightModule) (n : ℤ) :
    ((Bimodule.ofFunctor F).tensorRight M).CohGE n ↔ (F.restrictRight M).CohGE n :=
  ⟨fun h c => GComplex.CohGE.of_surjective ((F.tensorRightAug M).app c)
      (F.tensorRightAug_quasiIso M c).2 (h c),
    fun h c => GComplex.CohGE.of_injective ((F.tensorRightAug M).app c)
      (F.tensorRightAug_quasiIso M c).1 (h c)⟩

/-- The reassociated change-of-rings augmentation
`(M ⊗ᴸ_D D(F -, -)) ⊗ᴸ_C X → M|_C ⊗ᴸ_C X` (X l.3806–3810).
Identifying its source with `M ⊗ᴸ_D (D ⊗ᴸ_C X)` still requires K.0 reassociation. -/
noncomputable def DGFunctor.changeOfRingsAug (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) :
    GComplex.Hom (barTensor ((Bimodule.ofFunctor F).tensorRight M) X)
      (barTensor (F.restrictRight M) X) :=
  barMapRight (F.tensorRightAug M) X

/-- The double length-zero pairing is sent to the restricted pairing after the
`D` action. This fixes the specified comparison on cut inputs (X l.8147–8151). -/
theorem DGFunctor.changeOfRingsAug_pair (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (c : C.Obj) (d : D.Obj) (m : (M.obj d).V)
    (f : (D.Hom (F.obj c) d).V) (x : (X.obj c).V) :
    (F.changeOfRingsAug M X).f
      ((barPair ((Bimodule.ofFunctor F).tensorRight M) X c).f
        (((barPair M ((Bimodule.ofFunctor F).left c) d).f (m ⊗ₜ f)) ⊗ₜ x)) =
      (barPair (F.restrictRight M) X c).f (M.actR (F.obj c) d m f ⊗ₜ x) := by
  exact (barMapRight_pair (F.tensorRightAug M) X c _ x).trans
    (congrArg (fun z => (barPair (F.restrictRight M) X c).f (z ⊗ₜ x))
      (F.tensorRightAug_pair M c d m f))

end ExoticS4.DGCat
