/-
The length-zero augmentation of the relative resolution (X l.3808, 8148–8152).
-/
module

public import ExoticS4.Lib.Homological.DGCat.DerivedChangeOfRings
public import ExoticS4.Lib.Strict.BarPushforward
public import ExoticS4.Lib.Strict.BarRightUnit

/-!
# The first augmentation of the relative bar resolution

The degree-zero relative term is derived induction of the restricted module.
Its augmentation pushes forward the ordinary source bar and applies the
co-Yoneda counit. At each covered target object it admits a chain section
obtained by inserting the identity at a source lift.
-/

@[expose] public section

set_option maxSynthPendingDepth 16

namespace ExoticS4.DGCat

open Strict TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- The canonical comparison from the restricted source bar to the target bar
(X l.8148–8152). -/
noncomputable def DGFunctor.restrictedBarComparison (F : DGFunctor C D) (M : D.RightModule)
    (L : D.LeftModule) :
    GComplex.Hom (barTensor (F.restrictRight M) (F.restrictLeft L)) (barTensor M L) :=
  F.pushBarTensor (M₂ := M) (L₂ := L)
    { app c := GComplex.Hom.id ((F.restrictRight M).obj c)
      natural _ _ _ _ := rfl }
    { app c := GComplex.Hom.id ((F.restrictLeft L).obj c)
      natural _ _ _ _ := rfl }

/-- The canonical comparison preserves the pair at a specified source lift. -/
theorem DGFunctor.restrictedBarComparison_pair (F : DGFunctor C D) (M : D.RightModule)
    (L : D.LeftModule) (c : C.Obj) (m : (M.obj (F.obj c)).V) (x : (L.obj (F.obj c)).V) :
    (F.restrictedBarComparison M L).f
      ((barPair (F.restrictRight M) (F.restrictLeft L) c).f (m ⊗ₜ x)) =
      (barPair M L (F.obj c)).f (m ⊗ₜ x) := by
  change (F.restrictedBarComparison M L).f
      (barLayerIncl (F.restrictRight M) (F.restrictLeft L) 0
        (layerGen (F.restrictRight M) (F.restrictLeft L).obj c m x)) = _
  unfold DGFunctor.restrictedBarComparison
  erw [F.pushBarTensor_incl, F.pushBarLayer_gen]
  rfl

/-- The augmentation of the zeroth relative term at a target object (X l.8148–8152). -/
noncomputable def DGFunctor.relativeAugApp (F : DGFunctor C D) (L : D.LeftModule)
    (d : D.Obj) : GComplex.Hom ((F.induceLeft (F.restrictLeft L)).obj d) (L.obj d) :=
  (coyonedaAug L d).comp
    (F.restrictedBarComparison (D.coyoneda d) L)

/-- The relative augmentation vanishes on the positive ordinary source bar lengths. -/
theorem DGFunctor.relativeAugApp_succ (F : DGFunctor C D) (L : D.LeftModule) (d : D.Obj)
    (s : ℕ) (x : (barLayer (F.restrictRight (D.coyoneda d)) (F.restrictLeft L) (s + 1)).V) :
    (F.relativeAugApp L d).f
      (barLayerIncl (F.restrictRight (D.coyoneda d)) (F.restrictLeft L) (s + 1) x) = 0 := by
  change (coyonedaAug L d).f
    ((F.restrictedBarComparison (D.coyoneda d) L).f
      (barLayerIncl (F.restrictRight (D.coyoneda d)) (F.restrictLeft L) (s + 1) x)) = _
  rw [DGFunctor.restrictedBarComparison, F.pushBarTensor_incl, coyonedaAug_incl_succ]

/-- The zeroth relative augmentation on empty words applies the target action
(X l.8148–8152). -/
theorem DGFunctor.relativeAugApp_pair (F : DGFunctor C D) (L : D.LeftModule) (d : D.Obj)
    (c : C.Obj) (f : (D.Hom (F.obj c) d).V) (x : (L.obj (F.obj c)).V) :
    (F.relativeAugApp L d).f
      ((barPair (F.restrictRight (D.coyoneda d)) (F.restrictLeft L) c).f (f ⊗ₜ x)) =
      L.actL (F.obj c) d f x := by
  have h := F.restrictedBarComparison_pair (D.coyoneda d) L c f x
  refine (congrArg (coyonedaAug L d).f h).trans ?_
  exact (coyonedaAugV_incl L d 0 _).trans (coyonedaAug0_gen L d (F.obj c) f x)

/-- The zeroth relative augmentation is equivariant under the target actions
(X l.8148–8152). -/
noncomputable def DGFunctor.relativeAug (F : DGFunctor C D) (L : D.LeftModule) :
    (F.induceLeft (F.restrictLeft L)).Hom L where
  app := F.relativeAugApp L
  natural d e g x := by
    let P := (F.restrictLeft L).asBimodule
    let Q := Bimodule.ofFunctor F
    change (F.relativeAugApp L e).f (((P.tensor Q).left ()).actL d e g x) =
      L.actL d e g ((F.relativeAugApp L d).f x)
    erw [Bimodule.BarReassociate.tensor_actL P Q () d e g x]
    suffices h : (F.relativeAugApp L e).f ∘ₗ P.barActL Q () d e g =
        L.actL d e g ∘ₗ (F.relativeAugApp L d).f from LinearMap.congr_fun h x
    refine barTensor_ext fun s y => ?_
    change (F.relativeAugApp L e).f
        (P.barActL Q () d e g (barLayerIncl (Q.right d) (F.restrictLeft L) s y)) =
      L.actL d e g ((F.relativeAugApp L d).f (barLayerIncl (Q.right d) (F.restrictLeft L) s y))
    erw [P.barActL_apply, barMapFirst_incl]
    cases s with
    | zero =>
      exact LinearMap.congr_fun (layerW_ext (M := Q.right d) (W := (F.restrictLeft L).obj)
        (f := (F.relativeAugApp L e).f ∘ₗ
        barLayerIncl (Q.right e) (F.restrictLeft L) 0 ∘ₗ
        mapFirstLayerW (fun c => (Q.left c).actL d e g) (F.restrictLeft L).obj)
        (g := L.actL d e g ∘ₗ (F.relativeAugApp L d).f ∘ₗ
          barLayerIncl (Q.right d) (F.restrictLeft L) 0)
        (fun c f z => by
          change (F.relativeAugApp L e).f
            (barLayerIncl (Q.right e) (F.restrictLeft L) 0
              (mapFirstLayerW (M := Q.right d) (M' := Q.right e)
                (fun a => (Q.left a).actL d e g) (F.restrictLeft L).obj
                (layerGen (Q.right d) (F.restrictLeft L).obj c f z))) = _
          erw [mapFirstLayerW_gen]
          change (F.relativeAugApp L e).f
              ((barPair (Q.right e) (F.restrictLeft L) c).f (D.compL (F.obj c) d e g f ⊗ₜ z)) =
            L.actL d e g ((F.relativeAugApp L d).f
              ((barPair (Q.right d) (F.restrictLeft L) c).f (f ⊗ₜ z)))
          exact (F.relativeAugApp_pair L e c (D.compL (F.obj c) d e g f) z).trans
            ((L.actL_actL (F.obj c) d e f g z).symm.trans
              (congrArg (L.actL d e g) (F.relativeAugApp_pair L d c f z).symm)))) y
    | succ s =>
      erw [F.relativeAugApp_succ L e s _, F.relativeAugApp_succ L d s y, map_zero]

/-- Inserting the identity of a source lift gives a chain section of the
zeroth relative augmentation at that object (X l.8148–8152). -/
noncomputable def DGFunctor.relativeAugSection (F : DGFunctor C D) (L : D.LeftModule) (c : C.Obj) :
    GComplex.Hom (L.obj (F.obj c)) ((F.induceLeft (F.restrictLeft L)).obj (F.obj c)) where
  f := barLayerIncl (F.restrictRight (D.coyoneda (F.obj c))) (F.restrictLeft L) 0 ∘ₗ
    layerGen (F.restrictRight (D.coyoneda (F.obj c)))
      (F.restrictLeft L).obj c (D.id (F.obj c))
  comm := by
    let p := barPair (F.restrictRight (D.coyoneda (F.obj c))) (F.restrictLeft L) c
    refine LinearMap.ext fun x => ?_
    have hd := GComplex.tensor_d_tmul (D.Hom (F.obj c) (F.obj c)) (L.obj (F.obj c))
      (D.id (F.obj c)) x
    rw [D.id_closed, D.sgn_id, zero_tmul, zero_add] at hd
    exact (congrArg p.f hd.symm).trans (p.comm_apply _)
  deg_le h q x hx := (barPair (F.restrictRight (D.coyoneda (F.obj c))) (F.restrictLeft L) c).deg_le
    h q (GComplex.tmul_mem_tensorDeg _ _ (D.id_deg (F.obj c)) hx (zero_add h) (zero_add q))

/-- The identity section evaluates to the original coefficient (X l.8148–8152). -/
theorem DGFunctor.relativeAug_section (F : DGFunctor C D) (L : D.LeftModule) (c : C.Obj)
    (x : (L.obj (F.obj c)).V) :
    (F.relativeAugApp L (F.obj c)).f ((F.relativeAugSection L c).f x) = x :=
  (F.relativeAugApp_pair L (F.obj c) c (D.id (F.obj c)) x).trans (L.id_actL (F.obj c) x)

/-- Object surjectivity makes the zeroth relative augmentation surjective
on the cohomology of every target value (X l.8148–8152). -/
theorem DGFunctor.relativeAug_mapH_surjective (F : DGFunctor C D) (L : D.LeftModule)
    (hsurj : Function.Surjective F.obj) (d : D.Obj) :
    Function.Surjective ((F.relativeAug L).app d).mapH := by
  obtain ⟨c, rfl⟩ := hsurj d
  intro ξ
  refine ⟨(F.relativeAugSection L c).mapH ξ, ?_⟩
  exact (GComplex.Hom.mapH_comp _ _ ξ).symm.trans
    ((GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _) (F.relativeAug_section L c) ξ).trans
      (GComplex.Hom.mapH_id _ ξ))

/-- The successive remainders of the relative augmentation tower, with each
cofiber absorbing the suspension at that step (X l.3808–3811, 8148–8152). -/
noncomputable def DGFunctor.relativeRemainder (F : DGFunctor C D) (L : D.LeftModule) :
    ℕ → D.LeftModule
  | 0 => L
  | n + 1 => LeftModule.cone (F.relativeAug (F.relativeRemainder L n))

/-- The map from one remainder to the next is the inclusion of the target
into its induction counit's cofiber (X l.8148–8152). -/
noncomputable def DGFunctor.relativeRemainderStep (F : DGFunctor C D) (L : D.LeftModule)
    (n : ℕ) : (F.relativeRemainder L n).Hom (F.relativeRemainder L (n + 1)) where
  app d := GComplex.coneIncl ((F.relativeAug (F.relativeRemainder L n)).app d)
  natural d e g x := by
    let P := F.induceLeft (F.restrictLeft (F.relativeRemainder L n))
    let Q := F.relativeRemainder L n
    change (0, (Q.act d e).f (g ⊗ₜ x)) =
      TensorProduct.lift (P.coneAct Q d e) (g ⊗ₜ (0, x))
    erw [TensorProduct.lift.tmul, LeftModule.coneAct_apply]
    exact Prod.ext (by simp) rfl

/-- At a source lift the remainder step is null-homotopic on the underlying
complex. The homotopy inserts the identity into the suspended term
(X l.3808–3811, 8148–8152). -/
theorem DGFunctor.relativeRemainderStep_contract (F : DGFunctor C D) (L : D.LeftModule)
    (n : ℕ) (c : C.Obj) :
    ∃ h : ((F.relativeRemainder L n).obj (F.obj c)).V →ₗ[k]
        ((F.relativeRemainder L (n + 1)).obj (F.obj c)).V,
      ∀ x, ((F.relativeRemainder L (n + 1)).obj (F.obj c)).d (h x) +
        h (((F.relativeRemainder L n).obj (F.obj c)).d x) =
          ((F.relativeRemainderStep L n).app (F.obj c)).f x := by
  let Q := F.relativeRemainder L n
  let s := F.relativeAugSection Q c
  let ε := F.relativeAugApp Q (F.obj c)
  refine ⟨LinearMap.inl k _ _ ∘ₗ s.f, ?_⟩
  intro x
  change (GComplex.cone ε).d (s.f x, 0) + (s.f ((Q.obj (F.obj c)).d x), 0) = (0, x)
  rw [GComplex.cone_d_apply, ← s.comm_apply, F.relativeAug_section, map_zero]
  exact Prod.ext (neg_add_cancel _) ((add_zero _).trans (add_zero _))

end ExoticS4.DGCat
