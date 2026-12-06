module

public import ExoticS4.Lib.Gluing.MarkedExcision
public import ExoticS4.Lib.Annular.DerivedInduction
public import ExoticS4.Lib.Annular.TiltingSummand
public import ExoticS4.Lib.Homological.DGCat.BarModuleAssoc

/-!
# Derived base change of a signed cut Hom

F l.254–266, 561–576, 3554–3559. A coefficient placement acts on the
source of a cut Hom. The glued Hom has the action through the comparison
functor. Extension uses the two-sided bar of the coefficient algebra, so
it also applies to quotient maps. The cut and coefficient bars have
separate indices.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.CutBaseChange

open CategoryTheory Strict TensorProduct

variable {k : Type} [Field k] {R S B C D : DGCat k}

/-- A map of ordinary coefficient algebras as the one-object change of dg
categories (F l.1666–1673, 3554–3559). -/
def ofAlgHom {A A' : Type} [Ring A] [Ring A'] [Algebra k A] [Algebra k A']
    (σ : A →ₐ[k] A') : DGFunctor (ofAlgebra (k := k) A) (ofAlgebra (k := k) A') where
  obj := fun _ => ()
  map _ _ := Annular.ordinaryMap σ.toLinearMap
  map_id _ := σ.map_one
  map_comp _ _ _ (f g : A) := σ.map_mul g f

variable (compare : DGFunctor C D) (coeff : DGFunctor R C) (b : C.Obj)

/-- Compare the two right coefficient modules with their specified actions
(F l.561–576, 3554–3556). The target endpoint is independent of every
object of the coefficient placement. -/
def homMap : coeff.restrictRight (C.coyoneda b) ⟶
    coeff.restrictRight (compare.restrictRight (D.coyoneda (compare.obj b))) :=
  coeff.restrictRightFunctor.map (compare.coyonedaMap b)

/-- The cut map after derived extension, retaining the new coefficient
action (F l.3554–3559). For an ordinary algebra map use `ofAlgHom`. -/
def extend (σ : DGFunctor R S) :=
  σ.induceRightFunctor.map (homMap compare coeff b)

/-- The comparison is a quasi-isomorphism at every new coefficient object
once the original cut comparison is quasi-fully faithful (F l.574–576,
3554–3559). -/
theorem extend_quasiIso (σ : DGFunctor R S) (ff : compare.IsQuasiFullyFaithful) :
    S.rightModuleQuasiIso (extend compare coeff b σ) :=
  fun _ => barMapRight_quasiIso _ _ fun a => ff (coeff.obj a) b

/-- The two ways of changing scalars and comparing the cut agree in the
derived category. The horizontal identifications are the canonical
localization maps for the bar model (F l.3554–3559). -/
theorem derived_square (σ : DGFunctor R S) :
    σ.derivedInduceRight.map (R.rightModuleQuasiIso.Q.map (homMap compare coeff b)) ≫
        σ.derivedInduceRightFac.hom.app _ =
      σ.derivedInduceRightFac.hom.app _ ≫ S.rightModuleQuasiIso.Q.map (extend compare coeff b σ) :=
  σ.derivedInduceRightFac.hom.naturality (homMap compare coeff b)

/-- The bar map at scalar length zero applies the original cut comparison
and keeps the actual new scalar (F l.265–266, 3554–3556). -/
theorem extend_pair (σ : DGFunctor R S) (s : S.Obj) (r : R.Obj)
    (f : (C.Hom (coeff.obj r) b).V) (w : (S.Hom s (σ.obj r)).V) :
    let X := ((Bimodule.diagonal S).restrictTarget σ).left s
    ((extend compare coeff b σ).app s).f
        ((barPair (coeff.restrictRight (C.coyoneda b)) X r).f (f ⊗ₜ[k] w)) =
      (barPair _ X r).f (((compare.map (coeff.obj r) b).f f) ⊗ₜ[k] w) :=
  barMapRight_pair (homMap compare coeff b) (((Bimodule.diagonal S).restrictTarget σ).left s) r f w

section TwoBars

variable (P : Bimodule R B) (M : B.RightModule)
  (bank : P.tensorRight M ⟶ coeff.restrictRight (C.coyoneda b))

/-- First change coefficients on the incident bank, then take the seam
coend and read it in the derived geometric Hom (F l.574–576, 3554–3559).
The module map `bank` identifies the chosen two-bank model with the
source of the comparison, before extending scalars. -/
def readChangedBank (X : R.LeftModule) :
    GComplex.Hom (barTensor M (P.tensorLeft X))
      (barTensor (coeff.restrictRight (compare.restrictRight (D.coyoneda (compare.obj b)))) X) :=
  (barMapRight (bank ≫ homMap compare coeff b) X).comp (barModuleAssoc M P X)

/-- The change of order is invertible on chains. For any scalar word,
with an arbitrary (possibly positive-length) cut chain as its right
coefficient, apply the original cut map at the indicated end and keep the
whole scalar tail (F l.561–576, 3554–3559). -/
theorem readChangedBank_word (X : R.LeftModule) (n : ℕ) (r : R.Obj)
    (m : (barTensor M (P.left r)).V) (t : (barT X n r).V) :
    (readChangedBank compare coeff b P M bank X).f
      ((Bimodule.barAssocInv X.asBimodule P M.asBimodule () ()).f
        (Bimodule.tensorWord X.asBimodule (P.tensor M.asBimodule) () () n r m t)) =
    barLayerIncl _ X n (layerGen _ (barT X n) r
      ((compare.map (coeff.obj r) b).f ((bank.app r).f m)) t) :=
  let f := bank ≫ homMap compare coeff b
  let w := Bimodule.tensorWord X.asBimodule (P.tensor M.asBimodule) () () n r m t
  (congrArg (barMapRight f X).f
    (Bimodule.barAssoc_inv_apply X.asBimodule P M.asBimodule () () w)).trans
    ((barMapRV_incl f X n _).trans (congrArg (barLayerIncl _ X n)
      (mapRLayerW_gen f (barT X n) r m t)))

/-- Quasi-full faithfulness of the cut and an objectwise quasi-isomorphism
from its coefficient-linear bank presentation suffice after any derived
change of coefficients (F l.3554–3559). For extension along `σ : R → S`,
take `X` to be the left module of its graph at each new scalar object. -/
theorem readChangedBank_quasiIso (X : R.LeftModule) (ff : compare.IsQuasiFullyFaithful)
    (hb : R.rightModuleQuasiIso bank) :
    (readChangedBank compare coeff b P M bank X).QuasiIso :=
  have compQI {A A' A'' : GComplex k} (f : GComplex.Hom A A') (g : GComplex.Hom A' A'')
      (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso := by
    rw [GComplex.Hom.QuasiIso, show (g.comp f).mapH = g.mapH.comp f.mapH from
      LinearMap.ext (GComplex.Hom.mapH_comp g f)]
    exact hg.comp hf
  compQI _ _ (barModuleAssoc_quasiIso M P X)
    (barMapRight_quasiIso (bank ≫ homMap compare coeff b) X fun r =>
      compQI _ _ (hb r) (ff (coeff.obj r) b))

/-- An independently constructed specialized reading agrees on the whole
derived Hom if it reads each coefficient word by the original cut map.
The criterion includes all positive lengths of both bars (F l.569–576,
3554–3559). -/
theorem eq_readChangedBank (X : R.LeftModule)
    (g : GComplex.Hom (barTensor M (P.tensorLeft X))
      (barTensor (coeff.restrictRight (compare.restrictRight (D.coyoneda (compare.obj b)))) X))
    (words : ∀ n r (m : (barTensor M (P.left r)).V) (t : (barT X n r).V),
      g.f ((Bimodule.barAssocInv X.asBimodule P M.asBimodule () ()).f
        (Bimodule.tensorWord X.asBimodule (P.tensor M.asBimodule) () () n r m t)) =
      barLayerIncl _ X n (layerGen _ (barT X n) r
        ((compare.map (coeff.obj r) b).f ((bank.app r).f m)) t)) :
    g = readChangedBank compare coeff b P M bank X :=
  let i := Bimodule.barAssocInv X.asBimodule P M.asBimodule () ()
  let f := readChangedBank compare coeff b P M bank X
  have e : g.f.comp i.f = f.f.comp i.f :=
    Bimodule.tensorWord_ext (P := X.asBimodule) (Q := P.tensor M.asBimodule)
      fun n r m t => (words n r m t).trans
        (readChangedBank_word compare coeff b P M bank X n r m t).symm
  GComplex.Hom.ext (LinearMap.ext fun v =>
    let h := Bimodule.barAssoc_apply_inv X.asBimodule P M.asBimodule () () v
    (congrArg g.f h.symm).trans ((LinearMap.congr_fun e
      ((barModuleAssoc M P X).f v)).trans (congrArg f.f h)))

end TwoBars

end ExoticS4.DGCat.CutBaseChange

namespace ExoticS4.MarkedExcision

open DGCat Strict

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation}
  {T : ThomModel} {S : cut.Seam} {F : FaceTheory k o cut T} {C : S.ProductCollar}
  (E : MarkedExcision F C) {A A' : DGCat k}
  (coeff : DGFunctor A (E.bands.relTensor E.negative E.positive)) (σ : DGFunctor A A')

/-- At any scalar bar length the base-changed comparison reads an actual
marked band by the two-bank insertion at its own endpoints. The scalar
letters and the new coefficient tail survive intact (F l.254–266,
561–574, 3554–3559). -/
theorem baseChange_insert (r : A.Obj) (y : (E.bands.relTensor E.negative E.positive).Obj)
    (band : C.BandTangle (E.profile (coeff.obj r).1) (E.profile y.1)) (n : ℕ) (s : A'.Obj)
    (pair : (((E.negative.homModule (coeff.obj r).2.1 y.2.1).obj (E.bandObj _ _ band)).tensor
      ((E.positive.homModule (coeff.obj r).2.2 y.2.2).obj (E.bandObj _ _ band))).V)
    (tail : (barT (((Bimodule.diagonal A').restrictTarget σ).left s) n r).V) :
    let L := ((Bimodule.diagonal A').restrictTarget σ).left s
    let i := E.bands.relTensorInsert E.negative E.positive (coeff.obj r) y (E.bandObj _ _ band)
    ((CutBaseChange.extend E.compare coeff y σ).app s).f
      (barLayerIncl _ L n (layerGen _ (barT L n) r (i.f pair) tail)) =
    barLayerIncl _ L n (layerGen _ (barT L n) r
      ((E.insert (x := coeff.obj r) (y := y) band).f pair) tail) :=
  let f := CutBaseChange.homMap E.compare coeff y
  let L := ((Bimodule.diagonal A').restrictTarget σ).left s
  (barMapRV_incl f L n _).trans (congrArg (barLayerIncl _ L n)
    (mapRLayerW_gen f (barT L n) r _ tail))

end ExoticS4.MarkedExcision
