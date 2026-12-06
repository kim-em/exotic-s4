/-
The relative diagonal cofiber controls the successive augmentation remainders
(X l.3808–3811 and 8148–8152).
-/
module

public import ExoticS4.Lib.Homological.DGCat.LeftModuleSuspension
public import ExoticS4.Lib.Homological.DGCat.RelativeBarTerms
public import ExoticS4.Lib.Homological.DGCat.RelativeBarCounit
public import ExoticS4.Lib.Homological.DGCat.TensorLeftCone

/-!
# The restricted remainder

On restriction to the source, the induction counit composed with the
unit from the source diagonal is the co-Yoneda augmentation. Its cofiber
is therefore the suspension of the tested relative diagonal cofiber.
-/

@[expose] public section

namespace ExoticS4.DGCat

open Strict GComplex TensorProduct

set_option maxSynthPendingDepth 16

variable {k : Type} [CommRing k] {C D : DGCat k}

private theorem restrict_action (F : DGFunctor C D) (L : D.LeftModule) (a b : C.Obj)
    (g : (C.Hom a b).V) (x : (L.obj (F.obj a)).V) :
    (F.restrictLeft L).actL a b g x =
      L.actL (F.obj a) (F.obj b) ((F.map a b).f g) x := by
  change (L.act (F.obj a) (F.obj b)).f
    (TensorProduct.map (F.map a b).f LinearMap.id (g ⊗ₜ[k] x)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

private theorem restrict_induce_action (F : DGFunctor C D) (X : C.LeftModule) (a b : C.Obj)
    (g : (C.Hom a b).V) (x : ((F.induceLeft X).obj (F.obj a)).V) :
    (((Bimodule.ofFunctor F).restrictTarget F).tensorLeft X).actL a b g x =
      (F.restrictLeft (F.induceLeft X)).actL a b g x := by
  rw [restrict_action]
  erw [Bimodule.tensorLeft_actL, Bimodule.tensorLeft_actL]

/-- Restrict the induction counit, with the target diagonal restricted
in the corresponding bar coefficient (X l.3808–3811). -/
noncomputable def DGFunctor.relativeAugRestricted (F : DGFunctor C D) (L : D.LeftModule) :
    (((Bimodule.ofFunctor F).restrictTarget F).tensorLeft (F.restrictLeft L)).Hom
      (F.restrictLeft L) where
  app c := F.relativeAugApp L (F.obj c)
  natural a b g x := by
    change (F.relativeAugApp L (F.obj b)).f
        ((((Bimodule.ofFunctor F).restrictTarget F).tensorLeft (F.restrictLeft L)).actL a b g x) =
      (F.restrictLeft L).actL a b g ((F.relativeAugApp L (F.obj a)).f x)
    erw [restrict_induce_action F (F.restrictLeft L) a b g x,
      restrict_action F (F.induceLeft (F.restrictLeft L)) a b g x,
      restrict_action F L a b g ((F.relativeAugApp L (F.obj a)).f x)]
    exact (F.relativeAug L).natural (F.obj a) (F.obj b) ((F.map a b).f g) x

/-- The source-diagonal map induces the unit into the restricted induction
(X l.3808–3811). -/
noncomputable def DGFunctor.relativeUnit (F : DGFunctor C D) (X : C.LeftModule) :
    ((Bimodule.diagonal C).tensorLeft X).Hom
      (((Bimodule.ofFunctor F).restrictTarget F).tensorLeft X) :=
  F.relativeDiagonalMap.tensorLeft X

/-- The restricted counit composed with the diagonal unit is the co-Yoneda
augmentation, on all ordinary source bar lengths (X l.3808–3811). -/
theorem DGFunctor.relativeAugRestricted_unit (F : DGFunctor C D) (L : D.LeftModule)
    (a : C.Obj) :
    (((F.relativeAugRestricted L).app a).comp ((F.relativeUnit (F.restrictLeft L)).app a)).f =
      (coyonedaAug (F.restrictLeft L) a).f := by
  let X := F.restrictLeft L
  refine barTensor_ext (M := C.coyoneda a) (L := X) fun s y => ?_
  change (F.relativeAugApp L (F.obj a)).f
      ((barMapRight (F.relativeDiagonalMap.right a) X).f
        (barLayerIncl (C.coyoneda a) X s y)) =
    (coyonedaAug X a).f (barLayerIncl (C.coyoneda a) X s y)
  cases s with
  | zero =>
    suffices h : (F.relativeAugApp L (F.obj a)).f ∘ₗ
        (barMapRight (F.relativeDiagonalMap.right a) X).f ∘ₗ
          barLayerIncl (C.coyoneda a) X 0 =
        (coyonedaAug X a).f ∘ₗ barLayerIncl (C.coyoneda a) X 0 from LinearMap.congr_fun h y
    refine layerW_ext (M := C.coyoneda a) (W := X.obj) fun c f z => ?_
    change (F.relativeAugApp L (F.obj a)).f
        ((barMapRight (F.relativeDiagonalMap.right a) X).f
          ((barPair (C.coyoneda a) X c).f (f ⊗ₜ[k] z))) =
      (coyonedaAug X a).f ((barPair (C.coyoneda a) X c).f (f ⊗ₜ[k] z))
    erw [barMapRight_pair, F.relativeAugApp_pair]
    exact (restrict_action F L c a f z).symm.trans
      ((coyonedaAug0_gen X a c f z).symm.trans (coyonedaAugV_incl X a 0 _).symm)
  | succ s =>
    erw [barMapRight_f, barMapRV_incl, F.relativeAugApp_succ]

/-- Restriction commutes with the cone of the induction counit, by the
identity on each coefficient (X l.3808–3811). -/
noncomputable def DGFunctor.restrictRelativeAugCone (F : DGFunctor C D) (L : D.LeftModule) :
    (F.restrictLeft (LeftModule.cone (F.relativeAug L))).Hom
      (LeftModule.cone (F.relativeAugRestricted L)) where
  app c := GComplex.Hom.id (GComplex.cone (F.relativeAugApp L (F.obj c)))
  natural a b g z := by
    obtain ⟨x, y⟩ := z
    let p := F.induceLeft (F.restrictLeft L)
    let u := F.relativeAug L
    let v := F.relativeAugRestricted L
    let fg := (F.map a b).f g
    change (F.restrictLeft (LeftModule.cone u)).actL a b g (x, y) =
      (LeftModule.cone v).actL a b g (x, y)
    refine (restrict_action F (LeftModule.cone u) a b g (x, y)).trans ?_
    refine (LeftModule.cone_actL u (F.obj a) (F.obj b) fg x y).trans ?_
    refine Eq.trans (Prod.ext ?_ ?_) (LeftModule.cone_actL v a b g x y).symm
    · exact (congrArg (fun t => p.actL (F.obj a) (F.obj b) t x)
        ((F.map a b).sgn_apply g).symm).trans
        ((restrict_action F p a b ((C.Hom a b).sgn g) x).symm.trans
          (restrict_induce_action F (F.restrictLeft L) a b ((C.Hom a b).sgn g) x).symm)
    · exact (restrict_action F L a b g y).symm

/-- The restricted induction remainder compares to the shifted cone of
the relative unit as a map of left source modules (X l.3808–3811). -/
noncomputable def DGFunctor.relativeRemainderProjection (F : DGFunctor C D) (L : D.LeftModule) :
    (F.restrictLeft (LeftModule.cone (F.relativeAug L))).Hom
      (LeftModule.cone (F.relativeUnit (F.restrictLeft L))).suspend where
  app a := (GComplex.remainderProjection
    ((F.relativeUnit (F.restrictLeft L)).app a) ((F.relativeAugRestricted L).app a)).comp
      ((F.restrictRelativeAugCone L).app a)
  natural a b g z := by
    let u := F.relativeUnit (F.restrictLeft L)
    let v := F.relativeAugRestricted L
    let r := F.restrictRelativeAugCone L
    let p := LeftModule.remainderProjection u v
    exact (congrArg (p.app b).f (r.natural a b g z)).trans
      (p.natural a b g ((r.app a).f z))

/-- The restricted remainder projection is an objectwise quasi-isomorphism
(X l.3808–3811). -/
theorem DGFunctor.relativeRemainderProjection_quasiIso (F : DGFunctor C D)
    (L : D.LeftModule) (a : C.Obj) :
    ((F.relativeRemainderProjection L).app a).QuasiIso := by
  change (GComplex.remainderProjection ((F.relativeUnit (F.restrictLeft L)).app a)
    ((F.relativeAugRestricted L).app a)).QuasiIso
  apply GComplex.remainderProjection_quasiIso
  have h := coyonedaAug_quasiIso (F.restrictLeft L) a
  have he := F.relativeAugRestricted_unit L a
  have hh : (((F.relativeAugRestricted L).app a).comp
      ((F.relativeUnit (F.restrictLeft L)).app a)).mapH =
        (coyonedaAug (F.restrictLeft L) a).mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_congr (LinearMap.congr_fun he) ξ
  rw [GComplex.Hom.QuasiIso, hh]
  exact h

/-- The restricted induction remainder preserves the relative bound.
Testing with the diagonal cofiber increases the bound by one, which
its suspension cancels (X l.3808–3811). -/
theorem DGFunctor.relativeRemainder_hasRelativeBound {K : Type} [Field K]
    {A B : DGCat K} (F : DGFunctor A B) (hF : F.IsStrict) (L : B.LeftModule)
    {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) :
    (F.restrictLeft (LeftModule.cone (F.relativeAug L))).HasRelativeBound d := by
  intro M hM
  let X := F.restrictLeft L
  let u := F.relativeUnit X
  let Q := F.relativeCofiber
  let p := F.relativeRemainderProjection L
  have hQ : (barTensor M (Q.tensorLeft X)).CohGE (d + 1) := by
    apply GComplex.CohGE.of_injective _ (barModuleAssoc_quasiIso M Q X).1
    exact hL.add_test_bound _ (by
      simpa only [zero_add] using F.relativeCofiber_test_cohGE hF M hM)
  have hu : (barTensor M (LeftModule.cone u)).CohGE (d + 1) :=
    GComplex.CohGE.of_surjective _
      (barMap_quasiIso M (F.relativeDiagonalMap.tensorLeftCofiber X)
        (F.relativeDiagonalMap.tensorLeftCofiber_quasiIso X)).2 hQ
  have hs := (GComplex.shift_cohGE_iff (barTensor M (LeftModule.cone u)) d).2 hu
  have hσ := (barTensorSuspend M (LeftModule.cone u)).quasiIso_of_bijective
    (barTensorSuspend_bijective M (LeftModule.cone u))
  exact GComplex.CohGE.of_injective (barMap M p)
    (barMap_quasiIso M p (F.relativeRemainderProjection_quasiIso L)).1
    (GComplex.CohGE.of_surjective _ hσ.2 hs)

end ExoticS4.DGCat
