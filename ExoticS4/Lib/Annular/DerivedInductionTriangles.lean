module

public import ExoticS4.Lib.Annular.DerivedInduction
public import ExoticS4.Lib.Annular.DerivedInductionUnit
public import ExoticS4.Lib.Strict.BarUnitTriangle

/-!
# The triangle on induced modules

Before localization, the left triangle is represented by two ways of evaluating
a bar with one extra source diagonal. Its evaluation through the target action
is a quasi-isomorphism by reassociation and the right bar unit (X l.4330–4332).
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open CategoryTheory Strict TensorProduct Bimodule Bimodule.BarReassociate

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {C D : DGCat k}

/-- The evaluation for the left triangle factors through reassociation and
the right unit at the source diagonal (X l.4330–4332). -/
theorem DGFunctor.induceRight_triangle_induce_app (F : DGFunctor C D) (M : C.RightModule)
    (a : D.Obj) :
    let P := (diagonal D).restrictTarget F
    let I := diagonal C
    let Q := M.asBimodule
    let v : F.induceRight M.barResolution ⟶ F.induceRight M :=
      F.induceRightFunctor.map (F.induceRightUnitRoof M) ≫
        F.induceRightCounitHom (F.induceRight M)
    v.app a = (((rightUnitHom P).tensor (Hom.id Q)).comp (associatorInvHom P I Q)).app a () := by
  dsimp only
  let P := (diagonal D).restrictTarget F
  let I := diagonal C
  let Q := M.asBimodule
  let v : F.induceRight M.barResolution ⟶ F.induceRight M :=
    F.induceRightFunctor.map (F.induceRightUnitRoof M) ≫
      F.induceRightCounitHom (F.induceRight M)
  let w := ((rightUnitHom P).tensor (Hom.id Q)).comp (associatorInvHom P I Q)
  change v.app a = w.app a ()
  apply GComplex.Hom.ext
  refine tensorWord_ext (P := P) (Q := I.tensor Q) (c := a) (e := ()) fun t b y p => ?_
  refine LinearMap.congr_fun (tensorWord_ext
    (a := (v.app a).f ∘ₗ assocInsert P (I.tensor Q) a t b p ())
    (b := (w.app a ()).f ∘ₗ assocInsert P (I.tensor Q) a t b p ())
    fun s c m q => ?_) y
  let z := tensorWord I Q b () s c m q
  change (v.app a).f (tensorWord P (I.tensor Q) a () t b z p) =
    (w.app a ()).f (tensorWord P (I.tensor Q) a () t b z p)
  have hr : (w.app a ()).f (tensorWord P (I.tensor Q) a () t b z p) =
      tensorWord P Q a () s c m
        (mapT false (L := I.left b) (L' := P.left a)
          (fun d => ((rightUnitHom P).app a d).f ∘ₗ assocInsert P I a t b p d) s c q) := by
    change ((Hom.tensor (rightUnitHom P) (Hom.id Q)).app a ()).f
        (((associatorInvHom P I Q).app a ()).f (tensorWord P (I.tensor Q) a () t b z p)) = _
    erw [associatorInv_word P I Q a () t b s c m q p,
      Hom.tensor_word (rightUnitHom P) (Hom.id Q), mapT_comp]
    rfl
  rw [hr]
  cases t with
  | zero =>
    have hp : (fun d => ((rightUnitHom P).app a d).f ∘ₗ assocInsert P I a 0 b p d) =
        fun d => (D.compL a (F.obj b) (F.obj d)).flip p ∘ₗ (F.map b d).f :=
      funext fun d => LinearMap.ext fun f => rightUnitHom_pair P a d b f p
    erw [hp]
    change (F.induceRightCounitApp (F.induceRight M) a).f
        ((barMapRight (F.induceRightUnitRoof M) (P.left a)).f
          ((barPair M.barResolution (P.left a) b).f (z ⊗ₜ[k] p))) = _
    erw [barMapRight_pair, F.induceRightCounitApp_pair]
    change barMapV false M (L := P.left (F.obj b)) (L' := P.left a)
        (fun d => (D.compL a (F.obj b) (F.obj d)).flip p)
        (barMapV false M (L := I.left b) (L' := P.left (F.obj b)) (fun d => (F.map b d).f) z) = _
    erw [barMapV_comp false false M (L := I.left b) (L' := P.left (F.obj b)) (L'' := P.left a),
      barMapV_incl, mapLayerW_gen, par_false]
    rfl
  | succ t =>
    have hp : (fun d => ((rightUnitHom P).app a d).f ∘ₗ assocInsert P I a (t + 1) b p d) =
        fun _ => 0 := funext fun d => LinearMap.ext fun f => coyonedaAug_incl_succ (P.left a) d t _
    rw [hp, mapT_zero]
    change (F.induceRightCounitApp (F.induceRight M) a).f
        ((barMapRight (F.induceRightUnitRoof M) (P.left a)).f
          (barLayerIncl M.barResolution (P.left a) (t + 1)
            (layerGen M.barResolution (barT (P.left a) (t + 1)) b z p))) = _
    erw [barMapRight_f, barMapRV_incl, F.induceRightCounitApp_succ]
    exact (map_zero (barLayerIncl M (P.left a) s ∘ₗ layerGen M (barT (P.left a) s) c m)).symm

/-- The strict left composite is an objectwise quasi-isomorphism
(X l.4330–4332). -/
theorem DGFunctor.induceRight_triangle_induce_quasiIso (F : DGFunctor C D)
    (M : C.RightModule) : D.rightModuleQuasiIso
      (F.induceRightFunctor.map (F.induceRightUnitRoof M) ≫
        F.induceRightCounitHom (F.induceRight M)) := by
  intro a
  rw [F.induceRight_triangle_induce_app M a]
  let P := (diagonal D).restrictTarget F
  let I := diagonal C
  let Q := M.asBimodule
  let g := ((rightUnitHom P).tensor (Hom.id Q)).app a ()
  let f := (associatorInvHom P I Q).app a ()
  change (g.comp f).QuasiIso
  rw [GComplex.Hom.QuasiIso, show (g.comp f).mapH = g.mapH ∘ₗ f.mapH from
    LinearMap.ext (GComplex.Hom.mapH_comp g f)]
  exact (rightUnitHom_tensor_id_quasiIso P Q a ()).comp (barAssocInv_quasiIso P I Q a ())

end ExoticS4.DGCat
