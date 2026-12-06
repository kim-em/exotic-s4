module

public import ExoticS4.Lib.Homological.DGCat.FullBar
public import ExoticS4.Lib.Homological.DGCat.RelativeRemainderBound

/-!
# The bar through the smaller width category

X l.2224–2228, 2238–2242 uses the augmentation from the derived tensor through
the smaller category to the original diagonal or cap. The exterior source
category below can be an independent cap argument. Specializing the bimodule to
the diagonal gives the composition augmentation on Homs.
-/

@[expose] public section

namespace ExoticS4.DGCat

open Strict TensorProduct GComplex

variable {k : Type} [CommRing k] {C D E : DGCat k} (F : DGFunctor C D)

/-- Evaluating the actual change of bar on a target representable gives the
cofiber of the cap induction counit (X l.2224–2228, 2241–2242). -/
noncomputable def DGFunctor.representableConeComparison (L : D.LeftModule) (b : D.Obj) :
    GComplex.Hom (cone (F.restrictedBarComparison (D.coyoneda b) L))
      ((F.relativeRemainder L 1).obj b) :=
  coneMap _ (F.relativeAugApp L b) (coyonedaAug L b) (fun _ => rfl)

/-- Co-Yoneda identifies these cofibers over the original coefficient ring
(X l.2225–2228). -/
theorem DGFunctor.representableConeComparison_quasiIso (L : D.LeftModule) (b : D.Obj) :
    (F.representableConeComparison L b).QuasiIso :=
  coneMap_quasiIso _ _ _ _ (coyonedaAug_quasiIso L b)

/-- The cap counit commutes with end actions in each degree (X l.2241–2242). -/
theorem DGFunctor.relativeAugApp_map {L L' : D.LeftModule}
    (g : ∀ d, (L.obj d).V →ₗ[k] (L'.obj d).V)
    (hg : ∀ a b f x, g b (L.actL a b f x) = L'.actL a b f (g a x)) (d : D.Obj) :
    (F.relativeAugApp L' d).f ∘ₗ barMapV false (F.restrictRight (D.coyoneda d))
        (L := F.restrictLeft L) (L' := F.restrictLeft L') (fun c => g (F.obj c)) =
      g d ∘ₗ (F.relativeAugApp L d).f :=
  barTensor_ext fun
    | 0, y => LinearMap.congr_fun (layerW_ext
        (f := (F.relativeAugApp L' d).f ∘ₗ barMapV false (F.restrictRight (D.coyoneda d))
          (L := F.restrictLeft L) (L' := F.restrictLeft L') (fun c => g (F.obj c)) ∘ₗ
          barLayerIncl _ (F.restrictLeft L) 0)
        (g := g d ∘ₗ (F.relativeAugApp L d).f ∘ₗ barLayerIncl _ (F.restrictLeft L) 0)
        (fun c f x => (congrArg (F.relativeAugApp L' d).f
          (barMapV_pair false _ (L := F.restrictLeft L) (L' := F.restrictLeft L')
            (fun z => g (F.obj z)) c f x)).trans
          ((F.relativeAugApp_pair L' d c f _).trans
            ((hg (F.obj c) d f x).symm.trans
              (congrArg (g d) (F.relativeAugApp_pair L d c f x).symm))))) y
    | s + 1, y => (congrArg (F.relativeAugApp L' d).f
        (barMapV_incl false _ (L := F.restrictLeft L) (L' := F.restrictLeft L')
          (fun c => g (F.obj c)) (s + 1) y)).trans
        ((F.relativeAugApp_succ L' d s _).trans
          ((map_zero (g d)).symm.trans (congrArg (g d) (F.relativeAugApp_succ L d s y).symm)))

/-- The first arrow of X l.2227 with an arbitrary exterior argument. At the
diagonal bimodule its two end actions are pre- and postcomposition. -/
noncomputable def DGFunctor.widthCounit (P : Bimodule E D) :
    ((P.restrictTarget F).tensor (Bimodule.ofFunctor F)).Hom P where
  app a d := F.relativeAugApp (P.left a) d
  natural_right a b d x f :=
    (congrArg (F.relativeAugApp (P.left a) d).f
      (Bimodule.BarReassociate.tensor_actR (P.restrictTarget F) (Bimodule.ofFunctor F)
        a b d x f)).trans
      (LinearMap.congr_fun (F.relativeAugApp_map (L := P.left b) (L' := P.left a)
        (fun e => ((P.right e).actR a b).flip f)
        (fun e e' g y => (P.commute a b e e' g y f).symm) d) x)
  natural_left a d e g x := (F.relativeAug (P.left a)).natural d e g x

/-- The third term of the cap or diagonal triangle, retaining both original
category actions and the suspension sign (X l.2224–2228, 2241–2242). -/
noncomputable def DGFunctor.widthCofiber (P : Bimodule E D) : Bimodule E D :=
  (F.widthCounit P).cofiber

/-- Specialization to the diagonal has the composition differential on a
one-separator word through the smaller category (X l.2226–2228). -/
theorem DGFunctor.widthCounit_diagonal_pair (a b : D.Obj) (c : C.Obj)
    (f : (D.Hom (F.obj c) b).V) (g : (D.Hom a (F.obj c)).V) :
    ((F.widthCounit (Bimodule.diagonal D)).app a b).f
      ((barPair (F.restrictRight (D.coyoneda b)) (F.restrictLeft (D.yoneda a)) c).f
        (f ⊗ₜ g)) = D.compL a (F.obj c) b f g :=
  F.relativeAugApp_pair (D.yoneda a) b c f g

section Field

variable {K : Type} [Field K] {A B T : DGCat K} (J : DGFunctor A B)

/-- At each smaller-width object the induction counit recovers the original
cap. Quasi-full faithfulness suffices (X l.2224–2228). -/
theorem DGFunctor.relativeAugApp_quasiIso_of_isQuasiFullyFaithful
    (hJ : J.IsQuasiFullyFaithful) (L : B.LeftModule) (a : A.Obj) :
    (J.relativeAugApp L (J.obj a)).QuasiIso :=
  let u := (J.relativeUnit (J.restrictLeft L)).app a
  let v := J.relativeAugApp L (J.obj a)
  have hu : u.QuasiIso := barMapRight_quasiIso _ _ (fun x => hJ x a)
  have hcomp : Function.Bijective (v.mapH ∘ u.mapH) :=
    (show v.mapH ∘ u.mapH = (coyonedaAug (J.restrictLeft L) a).mapH from
      funext fun x => (GComplex.Hom.mapH_comp v u x).symm.trans
        (GComplex.Hom.mapH_congr (LinearMap.congr_fun (J.relativeAugRestricted_unit L a)) x)) ▸
      coyonedaAug_quasiIso (J.restrictLeft L) a
  (Function.Bijective.of_comp_iff v.mapH hu).mp hcomp

/-- The cap cofiber vanishes on every retained target object, including for
the diagonal evaluated at an arbitrary other endpoint (X l.2226–2228). -/
theorem DGFunctor.widthCofiber_acyclic_at_image (hJ : J.IsQuasiFullyFaithful)
    (P : Bimodule T B) (t : T.Obj) (a : A.Obj) :
    ((J.widthCofiber P).obj t (J.obj a)).Acyclic :=
  (J.relativeAugApp (P.left t) (J.obj a)).acyclic_cone
    (J.relativeAugApp_quasiIso_of_isQuasiFullyFaithful hJ (P.left t) a)

/-- The other endpoint of the diagonal also vanishes on the smaller category.
The free lift sends an arrow to its pair with the source identity, which the
composition counit evaluates to that arrow (X l.2226–2228). -/
theorem DGFunctor.widthDiagonal_acyclic_from_image (hJ : J.IsQuasiFullyFaithful)
    (a : A.Obj) (b : B.Obj) :
    ((J.widthCofiber (Bimodule.diagonal B)).obj (J.obj a) b).Acyclic :=
  let M := J.restrictRight (B.coyoneda b)
  let u := yonedaUnit M a
  let v := barMap M (J.yonedaMap a)
  let ε := J.relativeAugApp (B.yoneda (J.obj a)) b
  have pair (x : (M.obj a).V) : ε.f (v.f (u.f x)) = x :=
    (congrArg ε.f ((congrArg v.f (yonedaUnit_f M a x)).trans
      (barMap_pair M (J.yonedaMap a) a x (A.id a)))).trans
      ((J.relativeAugApp_pair (B.yoneda (J.obj a)) b a x _).trans
        ((congrArg (B.compL (J.obj a) (J.obj a) b x) (J.map_id a)).trans
          (B.compL_id (J.obj a) b x)))
  have h : ε.mapH ∘ (v.mapH ∘ u.mapH) = _root_.id := funext fun ξ =>
    (congrArg ε.mapH (GComplex.Hom.mapH_comp v u ξ).symm).trans
      ((GComplex.Hom.mapH_comp ε (v.comp u) ξ).symm.trans
        ((GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _) pair ξ).trans
          (GComplex.Hom.mapH_id _ ξ)))
  have huv := (barMap_quasiIso M (J.yonedaMap a) (fun c => hJ a c)).comp (yonedaUnit_quasiIso M a)
  ε.acyclic_cone ((Function.Bijective.of_comp_iff ε.mapH huv).mp (h ▸ Function.bijective_id))

/-- For actual nested width stages no faithfulness hypothesis is needed.
Their Hom complexes coincide at both retained objects (X l.2223–2228). -/
theorem fullSubcategoryMap_diagonal_acyclic {P Q : B.Obj → Prop} (h : ∀ b, P b → Q b)
    (a : (B.fullSubcategory P).Obj) (b : (B.fullSubcategory Q).Obj) :
    let F := fullSubcategoryMap h
    let K := F.widthCofiber (Bimodule.diagonal (B.fullSubcategory Q))
    (K.obj (F.obj a) b).Acyclic ∧ (K.obj b (F.obj a)).Acyclic :=
  let F := fullSubcategoryMap h
  have hF : F.IsQuasiFullyFaithful :=
    fun c d => (GComplex.Hom.id (B.Hom c.val d.val)).quasiIso_of_bijective Function.bijective_id
  ⟨F.widthDiagonal_acyclic_from_image hF a b,
    F.widthCofiber_acyclic_at_image hF (Bimodule.diagonal (B.fullSubcategory Q)) b a⟩

end Field

end ExoticS4.DGCat
