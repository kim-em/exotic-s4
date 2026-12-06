module

public import ExoticS4.Lib.Gluing.Theory
public import ExoticS4.Lib.Gluing.CutWidthPairing
public import ExoticS4.Lib.Annular.MarkedWireBaseChange
public import ExoticS4.Lib.Homological.DGCat.SectorInduction
public import ExoticS4.Lib.Homological.DGCat.SheetProjector
public import ExoticS4.Lib.Homological.DGCat.WidthPairing

/-!
# The marked bank classes in the two Kan-extended caps

For one actual cut, insert the positive and negative bank markings at the
identity of the localized cut object. Testing either derived cap against a
representable recovers the independent cap reading. This construction uses
the chosen cut and its lift before invoking width reduction.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.DGFunctor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Strict TensorProduct

variable {k : Type} [Field k] {C D : DGCat k} (F : DGFunctor C D)
    {M : C.RightModule} {L : C.LeftModule} {N : D.RightModule} {K : D.LeftModule}

/-- Insert a positive bank class at the identity arrow on the right of the
coefficient in the derived cap (X l.2023–2024, 2241–2242). -/
def posBankClass (a : C.Obj) (x : (M.obj a).H) : ((F.induceRight M).obj (F.obj a)).H :=
  (barPair M (F.restrictLeft (D.yoneda (F.obj a))) a).mapH₂ x
    ((D.Hom _ _).cls (D.id (F.obj a)) (D.id_closed _))

/-- The negative cap is covariant, so its identity arrow goes on the other
side of the marked coefficient (X l.2023–2024, 2241–2242). -/
def negBankClass (a : C.Obj) (x : (L.obj a).H) : ((F.induceLeft L).obj (F.obj a)).H :=
  (barPair (F.restrictRight (D.coyoneda (F.obj a))) L a).mapH₂
    ((D.Hom _ _).cls (D.id (F.obj a)) (D.id_closed _)) x

private theorem push_pair {M' : D.RightModule} {L' : D.LeftModule}
    (m : M.Hom (F.restrictRight M')) (l : L.Hom (F.restrictLeft L')) (a : C.Obj)
    (x : (M.obj a).V) (y : (L.obj a).V) :
    (F.pushBarTensor m l).f ((barPair M L a).f (x ⊗ₜ y)) =
      (barPair M' L' (F.obj a)).f ((m.app a).f x ⊗ₜ (l.app a).f y) := by
  change (F.pushBarTensor m l).f (barLayerIncl M L 0 (layerGen M L.obj a x y)) = _
  erw [F.pushBarTensor_incl, F.pushBarLayer_gen]
  rfl

/-- The unchanged left test along the localization functor (F l.3148–3158). -/
def restrictLeftIdentity (T : D.LeftModule) : (F.restrictLeft T).Hom (F.restrictLeft T) where
  app _ := GComplex.Hom.id _
  natural _ _ _ _ := rfl

/-- The unchanged right test along the localization functor (F l.3148–3158). -/
def restrictRightIdentity (T : D.RightModule) : (F.restrictRight T).Hom (F.restrictRight T) where
  app _ := GComplex.Hom.id _
  natural _ _ _ _ := rfl

/-- Test an independently specified right cap map at a representable and
then contract the target bar (F l.3148–3158, X l.2023–2024). -/
def posBankTest (v : M.Hom (F.restrictRight N)) (d : D.Obj) :
    GComplex.Hom ((F.induceRight M).obj d) (N.obj d) :=
  (yonedaAug N d).comp
    (F.pushBarTensor (L₁ := F.restrictLeft (D.yoneda d)) v (L₂ := D.yoneda d)
      (F.restrictLeftIdentity (D.yoneda d)))

/-- The left representable test for the independent negative cap
(F l.3148–3158, X l.2023–2024). -/
def negBankTest (v : L.Hom (F.restrictLeft K)) (d : D.Obj) :
    GComplex.Hom ((F.induceLeft L).obj d) (K.obj d) :=
  (coyonedaAug K d).comp
    (F.pushBarTensor (M₁ := F.restrictRight (D.coyoneda d)) (M₂ := D.coyoneda d)
      (F.restrictRightIdentity (D.coyoneda d)) v)

private theorem comp_qi {A B D : GComplex k} (f : GComplex.Hom A B) (g : GComplex.Hom B D)
    (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso :=
  show Function.Bijective (g.comp f).mapH from
    (show (g.comp f).mapH = g.mapH.comp f.mapH from
      LinearMap.ext fun x => GComplex.Hom.mapH_comp g f x) ▸ hg.comp hf

/-- The two tested base-change hypotheses identify the actual stalk complexes
at every localized object (F l.3148–3158, X l.2023–2024). -/
theorem bankTests_quasiIso (v : M.Hom (F.restrictRight N)) (w : L.Hom (F.restrictLeft K))
    (hv : ∀ T : D.LeftModule, (F.pushBarTensor v (L₂ := T) (F.restrictLeftIdentity T)).QuasiIso)
    (hw : ∀ T : D.RightModule, (F.pushBarTensor (M₂ := T) (F.restrictRightIdentity T) w).QuasiIso)
    (d : D.Obj) : (F.posBankTest v d).QuasiIso ∧ (F.negBankTest w d).QuasiIso :=
  ⟨comp_qi _ _ (hv (D.yoneda d)) (yonedaAug_quasiIso N d),
    comp_qi _ _ (hw (D.coyoneda d)) (coyonedaAug_quasiIso K d)⟩

/-- The positive representable tests are components of the canonical strict
map of right modules. This identifies the actions of all target arrows
(F l.3148–3158, X l.2241–2242). -/
theorem posBankTest_eq (v : M.Hom (F.restrictRight N)) (d : D.Obj) :
    F.posBankTest v d = (CutBaseChange.residueAug F v).app d := by
  let R := F.restrictLeft (D.yoneda d)
  let ε := F.induceRightCounitApp N d
  apply GComplex.Hom.ext
  refine barTensor_ext fun s y => ?_
  change (yonedaAug N d).f ((F.pushBarTensor v (F.restrictLeftIdentity (D.yoneda d))).f
    (barLayerIncl M R s y)) = ε.f ((barMapRight v R).f (barLayerIncl M R s y))
  cases s with
  | zero =>
    refine LinearMap.congr_fun (layerW_ext
      (f := (F.posBankTest v d).f ∘ₗ barLayerIncl M R 0)
      (g := ε.f ∘ₗ (barMapRight v R).f ∘ₗ barLayerIncl M R 0) fun c m p => ?_) y
    exact (congrArg (yonedaAug N d).f
      (push_pair F v (F.restrictLeftIdentity (D.yoneda d)) c m p)).trans
      (((yonedaAugV_incl N d 0 _).trans (yonedaAug0_gen N d (F.obj c) _ _)).trans
        ((congrArg ε.f (barMapRight_pair v R c m p)).trans
          (F.induceRightCounitApp_pair N d c _ p)).symm)
  | succ s =>
    erw [F.pushBarTensor_incl, yonedaAug_incl_succ]

/-- On the negative side the representable tests form the canonical left
module map, including its action on nonclosed arrows (X l.2241–2242). -/
theorem negBankTest_eq (v : L.Hom (F.restrictLeft K)) (d : D.Obj) :
    F.negBankTest v d = (F.inducedAug L K v).app d := by
  let R := (Bimodule.ofFunctor F).right d
  let ε := F.relativeAugApp K d
  apply GComplex.Hom.ext
  refine barTensor_ext fun s y => ?_
  change (coyonedaAug K d).f ((F.pushBarTensor (F.restrictRightIdentity (D.coyoneda d)) v).f
    (barLayerIncl R L s y)) = ε.f ((barMap R v).f (barLayerIncl R L s y))
  cases s with
  | zero =>
    refine LinearMap.congr_fun (layerW_ext
      (f := (F.negBankTest v d).f ∘ₗ barLayerIncl R L 0)
      (g := ε.f ∘ₗ (barMap R v).f ∘ₗ barLayerIncl R L 0) fun c p m => ?_) y
    exact (congrArg (coyonedaAug K d).f
      (push_pair F (F.restrictRightIdentity (D.coyoneda d)) v c p m)).trans
      (((coyonedaAugV_incl K d 0 _).trans (coyonedaAug0_gen K d (F.obj c) _ _)).trans
        (F.inducedAug_pair L K v d c p m).symm)
  | succ s =>
    erw [F.pushBarTensor_incl, coyonedaAug_incl_succ]

/-- The representable tests alone identify both cap modules throughout the
paired width cofiber, retaining their residual actions and every bar length
(X l.2225–2228, 2241–2242). -/
theorem widthCofiber_bankTests {Old : DGCat k} (J : DGFunctor Old D)
    (v : M.Hom (F.restrictRight N)) (w : L.Hom (F.restrictLeft K))
    (hv : ∀ d, (F.posBankTest v d).QuasiIso) (hw : ∀ d, (F.negBankTest w d).QuasiIso) :
    ((J.widthCofiber (Bimodule.diagonal D)).mapCaps
      (CutBaseChange.residueAug F v) (F.inducedAug L K w)).QuasiIso :=
  (J.widthCofiber (Bimodule.diagonal D)).mapCaps_quasiIso _ _
    (fun d => F.posBankTest_eq v d ▸ hv d) (fun d => F.negBankTest_eq w d ▸ hw d)

private theorem test_right_id {A B U V : GComplex k} (μ : GComplex.Hom (A.tensor B) U)
    (f : GComplex.Hom U V) (g : GComplex.Hom A V) {e : B.V} (he : B.d e = 0)
    (h : ∀ x, f.f (μ.f (x ⊗ₜ e)) = g.f x) (x : A.H) :
    f.mapH (μ.mapH₂ x (B.cls e he)) = g.mapH x := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls x
  rw [μ.mapH₂_cls hx he, f.mapH_cls, g.mapH_cls]
  exact GComplex.cls_congr _ _ _ (h x)

private theorem test_left_id {A B U V : GComplex k} (μ : GComplex.Hom (A.tensor B) U)
    (f : GComplex.Hom U V) (g : GComplex.Hom B V) {e : A.V} (he : A.d e = 0)
    (h : ∀ y, f.f (μ.f (e ⊗ₜ y)) = g.f y) (y : B.H) :
    f.mapH (μ.mapH₂ (A.cls e he) y) = g.mapH y := by
  obtain ⟨y, hy, rfl⟩ := GComplex.exists_cls y
  rw [μ.mapH₂_cls he hy, f.mapH_cls, g.mapH_cls]
  exact GComplex.cls_congr _ _ _ (h y)

/-- The test sends the positive identity-tail marking to the specified
coefficient map on the same bank class (F l.275–280, X l.2023–2024). -/
theorem posBankTest_class (v : M.Hom (F.restrictRight N)) (a : C.Obj) (x : (M.obj a).H) :
    (F.posBankTest v (F.obj a)).mapH (F.posBankClass a x) = (v.app a).mapH x := by
  refine test_right_id (barPair M (F.restrictLeft (D.yoneda (F.obj a))) a)
    (F.posBankTest v (F.obj a)) (v.app a) (D.id_closed _) (fun m => ?_) x
  let d := F.obj a
  let l := F.restrictLeftIdentity (D.yoneda d)
  exact (congrArg (yonedaAug N d).f (push_pair F v l a m (D.id d))).trans
    (((yonedaAugV_incl N d 0 _).trans (yonedaAug0_gen N d d _ _)).trans (N.actR_id d _))

/-- The negative identity-head marking evaluates with the covariant action
(F l.275–280, X l.2023–2024). -/
theorem negBankTest_class (v : L.Hom (F.restrictLeft K)) (a : C.Obj) (x : (L.obj a).H) :
    (F.negBankTest v (F.obj a)).mapH (F.negBankClass a x) = (v.app a).mapH x := by
  refine test_left_id (barPair (F.restrictRight (D.coyoneda (F.obj a))) L a)
    (F.negBankTest v (F.obj a)) (v.app a) (D.id_closed _) (fun m => ?_) x
  let d := F.obj a
  let r := F.restrictRightIdentity (D.coyoneda d)
  exact (congrArg (coyonedaAug K d).f (push_pair F r v a (D.id d) m)).trans
    (((coyonedaAugV_incl K d 0 _).trans (coyonedaAug0_gen K d d _ _)).trans (K.id_actL d _))

/-- On an original sewn class the two representable tests at the same object
give exactly the geometric pushforward of the pair (F l.275–280, X l.2023–2024). -/
theorem pushBarTensor_bankTests (v : M.Hom (F.restrictRight N)) (w : L.Hom (F.restrictLeft K))
    (a : C.Obj) (x : (M.obj a).H) (y : (L.obj a).H) :
    (F.pushBarTensor v w).mapH ((barPair M L a).mapH₂ x y) =
      (barPair N K (F.obj a)).mapH₂ ((F.posBankTest v _).mapH (F.posBankClass a x))
        ((F.negBankTest w _).mapH (F.negBankClass a y)) := by
  rw [F.posBankTest_class, F.negBankTest_class]
  exact GComplex.Hom.mapH₂_natural _ _ (v.app a) (w.app a) (F.pushBarTensor v w)
    (push_pair F v w a) x y

end ExoticS4.DGCat.DGFunctor

namespace ExoticS4.DGCat.DGFunctor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Strict TensorProduct

variable {k : Type} [Field k] {C D : DGCat k} (F : DGFunctor C D)
    (M : C.RightModule) (L : C.LeftModule)

/-- Reassociate a localized length-zero pairing through the Kan comparison.
The identity at the actual cut object acts on the positive marking, leaving
the original negative marking at the source end (F l.275–280, X l.2241–2242). -/
theorem derivedChangeOfRings_bankClasses (a : C.Obj) (x : (M.obj a).H) (y : (L.obj a).H) :
    (F.derivedChangeOfRings (F.induceRight M) L).mapH
      ((barPair (F.induceRight M) (F.induceLeft L) (F.obj a)).mapH₂
        (F.posBankClass a x) (F.negBankClass a y)) =
      (barPair (F.restrictRight (F.induceRight M)) L a).mapH₂ (F.posBankClass a x) y := by
  obtain ⟨m, hm, he⟩ := GComplex.exists_cls (F.posBankClass a x)
  obtain ⟨l, hl, rfl⟩ := GComplex.exists_cls y
  rw [← he]
  unfold negBankClass
  erw [(barPair (F.restrictRight (D.coyoneda (F.obj a))) L a).mapH₂_cls (D.id_closed _) hl,
    (barPair (F.induceRight M) (F.induceLeft L) (F.obj a)).mapH₂_cls hm _,
    GComplex.Hom.mapH_cls, (barPair (F.restrictRight (F.induceRight M)) L a).mapH₂_cls hm hl]
  apply GComplex.cls_congr
  exact (F.derivedChangeOfRings_pair (F.induceRight M) L a (F.obj a) m (D.id _) l).trans
    (congrArg (fun z => (barPair (F.restrictRight (F.induceRight M)) L a).f (z ⊗ₜ l))
      ((F.induceRight M).actR_id _ m))

end ExoticS4.DGCat.DGFunctor

namespace ExoticS4.MarkedCutCaps

open DGCat Strict

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    {T : ThomModel} {face : FaceTheory k o cut T} {L : LasagnaTheory k}
    (caps : MarkedCutCaps k L face) {D : DGCat k} (loc : DGFunctor face.C D)

/-- The sewn class of two actual bank restrictions at the common tangle of a
transverse filling, in cap order. Both original integral lifts restrict from
the supplied lift of the filling (F l.275–280, 692–698, X l.2023–2024). -/
def localizedPairInCutOrder (f : Filling L.algebra.H X o (SurfaceData.empty X))
    (h : f.TransverseAt cut)
    (lift : FramedLift T (f.surface.pullback (Subtype.val : f.Exterior → X))) :
    (barTensor (loc.induceRight caps.pos) (loc.induceLeft caps.neg)).H :=
  let t := CutTangle.ofFilling h lift
  let pos := caps.markPos t (f.restrictBank h .pos) (f.restrictBankLift h T lift .pos)
    (Filling.BankRestriction.restrict_matches h lift .pos)
  let neg := caps.markNeg t (f.restrictBank h .neg) (f.restrictBankLift h T lift .neg)
    (Filling.BankRestriction.restrict_matches h lift .neg)
  (barPair _ _ (loc.obj (face.obj t))).mapH₂ (loc.posBankClass _ pos) (loc.negBankClass _ neg)

/-- Testing the localized geometric filling returns the original negative
bank and the induced positive bank at its marked cut object. This includes
the empty tangle and fillings in the positive vacuum cap (F l.275–280,
607–610, X l.2023–2024). -/
theorem localizedPairInCutOrder_test (f : Filling L.algebra.H X o (SurfaceData.empty X))
    (h : f.TransverseAt cut)
    (lift : FramedLift T (f.surface.pullback (Subtype.val : f.Exterior → X))) :
    let t := CutTangle.ofFilling h lift
    let pos := caps.markPos t (f.restrictBank h .pos) (f.restrictBankLift h T lift .pos)
      (Filling.BankRestriction.restrict_matches h lift .pos)
    let neg := caps.markNeg t (f.restrictBank h .neg) (f.restrictBankLift h T lift .neg)
      (Filling.BankRestriction.restrict_matches h lift .neg)
    (loc.derivedChangeOfRings (loc.induceRight caps.pos) caps.neg).mapH
      (caps.localizedPairInCutOrder loc f h lift) =
      (barPair _ caps.neg (face.obj t)).mapH₂ (loc.posBankClass _ pos) neg :=
  loc.derivedChangeOfRings_bankClasses caps.pos caps.neg _ _ _

end ExoticS4.MarkedCutCaps

namespace ExoticS4.ClosedEvaluation

open DGCat Strict

variable {k : Type} [Field k] {L : LasagnaTheory k} {X : ClosedSmooth4}
    {o : X.Orientation} {cut : Cut X} (E : ClosedEvaluation k L X o cut)
    {D : DGCat k} (loc : DGFunctor E.face.C D)

/-- In a positive torus cap the two tested markings give the image of the
actual lasagna filling. At j = 0 this is the empty filling. The negative
coefficient is the original marked vacuum (X l.269–272, 8162–8171). -/
theorem torusPairs_bankTests {M : D.RightModule} {N : D.LeftModule}
    (pos : E.capPos.Hom (loc.restrictRight M)) (neg : E.capNeg.Hom (loc.restrictLeft N))
    (cap : TorusCap X) (side : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ) :
    let a := E.face.vacObj
    let x := (E.capPos.obj a).cls (E.torusPos cap side j) (E.torusPos_closed cap side j)
    let y := (E.capNeg.obj a).cls E.emptyNeg E.emptyNeg_closed
    (loc.pushBarTensor pos neg).mapH (E.fromLasagna (L.torusPairs X o cap j)) =
      (barPair M N (loc.obj a)).mapH₂ ((loc.posBankTest pos _).mapH (loc.posBankClass a x))
        ((loc.negBankTest neg _).mapH (loc.negBankClass a y)) := by
  rw [E.fromLasagna_torus cap side j, ← barPair_mapH₂_eq_barClass]
  exact loc.pushBarTensor_bankTests pos neg _ _ _

end ExoticS4.ClosedEvaluation
