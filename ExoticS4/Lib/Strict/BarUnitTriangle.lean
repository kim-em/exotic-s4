/-
Unit coherence for dg bar composition, Route S K.0.
Paper F lines 214–216, 299–311, 662–690.
-/
module

public import ExoticS4.Lib.Strict.BarCoherence
public import ExoticS4.Lib.Strict.BarUnitEquivalences
public import Mathlib.CategoryTheory.Localization.Construction

/-!
# The unit triangle for dg bars

Each exterior unit commutes strictly with reassociation. A second diagonal
at the middle cut gives three possible evaluations. Their strict comparison
identities, the pentagon, and cancellation of the bar-tested augmentations
prove the unit triangle in the localized category of bimodules.
-/

@[expose] public section

namespace ExoticS4.Strict.Bimodule

open DGCat DGCat.BarEndpoint BarReassociate

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [CommRing k] {C D E : DGCat k}

private theorem leftUnit_word_zero (P : Bimodule C D) (c : C.Obj) (d : D.Obj)
    (a : C.Obj) (p : (P.obj a d).V) (g : (C.Hom c a).V) :
    ((leftUnitHom P).app c d).f (tensorWord (diagonal C) P c d 0 a p g) =
      (P.right d).actR c a p g :=
  (yonedaAugV_incl (P.right d) c 0 _).trans (yonedaAug0_gen (P.right d) c a p g)

private theorem leftUnit_word_succ (P : Bimodule C D) (c : C.Obj) (d : D.Obj)
    (s : ℕ) (a : C.Obj) (p : (P.obj a d).V) (v : (barT ((diagonal C).left c) (s + 1) a).V) :
    ((leftUnitHom P).app c d).f (tensorWord (diagonal C) P c d (s + 1) a p v) = 0 :=
  yonedaAug_incl_succ (P.right d) c s _

private theorem rightUnit_word_zero (P : Bimodule C D) (c : C.Obj) (d e : D.Obj)
    (g : (D.Hom e d).V) (p : (P.obj c e).V) :
    ((rightUnitHom P).app c d).f (tensorWord P (diagonal D) c d 0 e g p) =
      (P.left c).actL e d g p :=
  (coyonedaAugV_incl (P.left c) d 0 _).trans (coyonedaAug0_gen (P.left c) d e g p)

private theorem rightUnit_word_succ (P : Bimodule C D) (c : C.Obj) (d : D.Obj)
    (s : ℕ) (e : D.Obj) (g : (D.Hom e d).V) (v : (barT (P.left c) (s + 1) e).V) :
    ((rightUnitHom P).app c d).f (tensorWord P (diagonal D) c d (s + 1) e g v) = 0 :=
  coyonedaAug_incl_succ (P.left c) d s _

private theorem comp_app (P Q R : Bimodule C D) (f : Hom Q R) (g : Hom P Q)
    (c : C.Obj) (d : D.Obj) (x : (P.obj c d).V) :
    ((f.comp g).app c d).f x = (f.app c d).f ((g.app c d).f x) := rfl

private theorem id_app (P : Bimodule C D) (c : C.Obj) (d : D.Obj) (x : (P.obj c d).V) :
    ((Hom.id P).app c d).f x = x := rfl

/-- The two augmentations of the double diagonal agree, already on chains. -/
theorem diagonal_leftUnitHom_eq_rightUnitHom (C : DGCat k) :
    leftUnitHom (diagonal C) = rightUnitHom (diagonal C) := by
  refine Hom.ext fun c d x => LinearMap.congr_fun (tensorWord_ext fun s a p v => ?_) x
  cases s with
  | zero =>
    exact (leftUnit_word_zero (diagonal C) c d a p v).trans
      (rightUnit_word_zero (diagonal C) c d a p v).symm
  | succ s =>
    exact (leftUnit_word_succ (diagonal C) c d s a p v).trans
      (rightUnit_word_succ (diagonal C) c d s a p v).symm

/-- Augmenting an exterior diagonal on the left commutes with reassociation. -/
theorem leftUnitHom_tensor (P : Bimodule C D) (Q : Bimodule D E) :
    leftUnitHom (P.tensor Q) =
      ((leftUnitHom P).tensor (Hom.id Q)).comp (associatorInvHom (diagonal C) P Q) := by
  let I := diagonal C
  let f := leftUnitHom (P.tensor Q)
  let g := ((leftUnitHom P).tensor (Hom.id Q)).comp (associatorInvHom I P Q)
  refine Hom.ext fun c e x => LinearMap.congr_fun (tensorWord_ext fun t a y v => ?_) x
  refine LinearMap.congr_fun (tensorWord_ext
    (a := (f.app c e).f ∘ₗ assocInsert I (P.tensor Q) c t a v e)
    (b := (g.app c e).f ∘ₗ assocInsert I (P.tensor Q) c t a v e)
    (fun s d q p => ?_)) y
  let w := tensorWord I (P.tensor Q) c e t a (tensorWord P Q a e s d q p) v
  change (f.app c e).f w = (g.app c e).f w
  dsimp only [g, w, comp_app]
  erw [associatorInv_word I P Q c e t a s d q p]
  erw [Hom.tensor_word (leftUnitHom P) (Hom.id Q), mapT_comp]
  change (f.app c e).f w = tensorWord P Q c e s d q
    (mapT false (L := P.left a) (L' := P.left c)
      (fun d' => ((leftUnitHom P).app c d').f ∘ₗ assocInsert I P c t a v d') s d p)
  cases t with
  | zero =>
    have he : (fun d' => ((leftUnitHom P).app c d').f ∘ₗ assocInsert I P c 0 a v d') =
        fun d' => ((P.right d').actR c a).flip v :=
      funext fun d' => LinearMap.ext fun z => leftUnit_word_zero P c d' a z v
    rw [he]
    have h := leftUnit_word_zero (P.tensor Q) c e a (tensorWord P Q a e s d q p) v
    erw [tensor_actR, barActR_apply, barMapV_incl, mapLayerW_gen, par_false] at h
    exact h
  | succ t =>
    have he : (fun d' => ((leftUnitHom P).app c d').f ∘ₗ assocInsert I P c (t + 1) a v d') =
        fun _ => 0 :=
      funext fun d' => LinearMap.ext fun z => leftUnit_word_succ P c d' t a z v
    rw [he, mapT_zero]
    erw [leftUnit_word_succ (P.tensor Q) c e t a]
    exact (map_zero (barLayerIncl (Q.right e) (P.left c) s ∘ₗ
      layerGen (Q.right e) (barT (P.left c) s) d q)).symm

/-- Augmenting an exterior diagonal on the right commutes with reassociation. -/
theorem rightUnitHom_tensor (P : Bimodule C D) (Q : Bimodule D E) :
    (rightUnitHom (P.tensor Q)).comp (associatorInvHom P Q (diagonal E)) =
      (Hom.id P).tensor (rightUnitHom Q) := by
  let I := diagonal E
  let f := (rightUnitHom (P.tensor Q)).comp (associatorInvHom P Q I)
  let g := (Hom.id P).tensor (rightUnitHom Q)
  refine Hom.ext fun c e x => LinearMap.congr_fun (tensorWord_ext fun t a y v => ?_) x
  refine LinearMap.congr_fun (tensorWord_ext
    (a := (f.app c e).f ∘ₗ assocInsert P (Q.tensor I) c t a v e)
    (b := (g.app c e).f ∘ₗ assocInsert P (Q.tensor I) c t a v e)
    (fun s d q p => ?_)) y
  let w := tensorWord P (Q.tensor I) c e t a (tensorWord Q I a e s d q p) v
  change (f.app c e).f w = (g.app c e).f w
  dsimp only [f, g, w, comp_app]
  erw [associatorInv_word P Q I c e t a s d q p, Hom.tensor_word (Hom.id P) (rightUnitHom Q)]
  erw [mapT_id (L := P.left c) t a v]
  cases s with
  | zero =>
    erw [rightUnit_word_zero (P.tensor Q) c e d, rightUnit_word_zero Q a e d]
    exact (assocInsert_natural P Q c t a v d e q p).symm
  | succ s =>
    erw [rightUnit_word_succ (P.tensor Q) c e s d, rightUnit_word_succ Q a e s d]
    exact (map_zero (assocInsert P Q c t a v e)).symm

private noncomputable def unitEarlier (P : Bimodule C D) (Q : Bimodule D E) :
    Hom (P.tensor ((diagonal D).tensor Q)) (P.tensor Q) :=
  ((rightUnitHom P).tensor (Hom.id Q)).comp (associatorInvHom P (diagonal D) Q)

private noncomputable def unitLater (P : Bimodule C D) (Q : Bimodule D E) :
    Hom (P.tensor ((diagonal D).tensor Q)) (P.tensor Q) :=
  (Hom.id P).tensor (leftUnitHom Q)

private noncomputable def unitMiddle (P : Bimodule C D) (Q : Bimodule D E) :
    Hom (P.tensor ((diagonal D).tensor ((diagonal D).tensor Q)))
      (P.tensor ((diagonal D).tensor Q)) :=
  (Hom.id P).tensor (leftUnitHom ((diagonal D).tensor Q))

private theorem unitLater_twice (P : Bimodule C D) (Q : Bimodule D E) :
    (unitLater P Q).comp ((Hom.id P).tensor ((Hom.id (diagonal D)).tensor (leftUnitHom Q))) =
      (unitLater P Q).comp (unitMiddle P Q) := by
  dsimp only [unitLater, unitMiddle]
  rw [Hom.tensor_comp, Hom.tensor_comp]
  exact congrArg ((Hom.id P).tensor) (leftUnitHom_natural (leftUnitHom Q))

private theorem interchange_unitEvaluations (P : Bimodule C D) (Q : Bimodule D E) :
    (unitEarlier P Q).comp ((Hom.id P).tensor ((Hom.id (diagonal D)).tensor (leftUnitHom Q))) =
      (unitLater P Q).comp (unitEarlier P ((diagonal D).tensor Q)) := by
  dsimp only [unitEarlier, unitLater]
  rw [Hom.comp_assoc, associatorInvHom_natural]
  rw [← Hom.comp_assoc, ← Hom.comp_assoc, Hom.tensor_comp, Hom.tensor_comp]
  simp only [Hom.tensor_id, Hom.comp_id, Hom.id_comp]

private theorem unitEarlier_twice (P : Bimodule C D) (Q : Bimodule D E) :
    (unitEarlier P Q).comp (unitEarlier P ((diagonal D).tensor Q)) =
      (unitEarlier P Q).comp (unitMiddle P Q) := by
  let I := diagonal D
  let r := rightUnitHom P
  let q := Hom.id Q
  let a := associatorInvHom P I Q
  let b := associatorInvHom P I (I.tensor Q)
  have h := associatorInvHom_natural r (Hom.id I) q
  rw [Hom.tensor_id] at h
  have hp :
      ((r.comp (r.tensor (Hom.id I))).tensor q).comp ((associatorInvHom P I I).tensor q) =
        (r.tensor q).comp (((Hom.id P).tensor (rightUnitHom I)).tensor q) := by
    simp only [Hom.tensor_comp]
    rw [rightUnitHom_natural r, Hom.comp_assoc, rightUnitHom_tensor]
  calc
    (unitEarlier P Q).comp (unitEarlier P (I.tensor Q)) =
        ((r.comp (r.tensor (Hom.id I))).tensor q).comp
          ((associatorInvHom (P.tensor I) I Q).comp b) := by
      change ((r.tensor q).comp a).comp ((r.tensor (Hom.id (I.tensor Q))).comp b) = _
      rw [Hom.comp_assoc, ← Hom.comp_assoc a, h, Hom.comp_assoc]
      rw [← Hom.comp_assoc (r.tensor q), Hom.tensor_comp, Hom.id_comp]
    _ = (unitEarlier P Q).comp (unitMiddle P Q) := by
      rw [associatorInvHom_pentagon P I I Q, ← Hom.comp_assoc _ ((associatorInvHom P I I).tensor q),
        hp, Hom.comp_assoc, ← Hom.comp_assoc (((Hom.id P).tensor (rightUnitHom I)).tensor q),
        ← associatorInvHom_natural (Hom.id P) (rightUnitHom I) q]
      rw [← diagonal_leftUnitHom_eq_rightUnitHom, Hom.comp_assoc (associatorInvHom P I Q),
        ← Hom.comp_assoc (r.tensor q) (associatorInvHom P I Q), Hom.tensor_comp,
        Hom.id_comp, ← leftUnitHom_tensor]
      rfl

private theorem quasiIso_comp {A B R : GComplex k} (g : GComplex.Hom B R)
    (f : GComplex.Hom A B) (hg : g.QuasiIso) (hf : f.QuasiIso) : (g.comp f).QuasiIso := by
  have h : (g.comp f).mapH = g.mapH ∘ₗ f.mapH := LinearMap.ext (g.mapH_comp f)
  change Function.Bijective _
  rw [h]
  exact hg.comp hf

open CategoryTheory

/-- The category of strict bimodule maps between two fixed dg categories. -/
scoped instance strictCategory : Category (Bimodule C E) where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp f := Hom.comp_id f
  comp_id f := Hom.id_comp f
  assoc f g h := Hom.comp_assoc h g f

/-- The weak equivalences used for the derived category of bimodules. -/
def objectwiseQuasiIso (C E : DGCat k) : MorphismProperty (Bimodule C E) :=
  fun _ _ f => ∀ c e, (f.app c e).QuasiIso

/-- The inverse-associator form of the unit triangle after localizing strict
bimodule maps at objectwise quasi-isomorphisms (F l.214–216, 299–311, 662–690).
The two evaluations become equal with a second diagonal inserted at the cut.
Cancellation uses the bar-tested unit quasi-isomorphisms. -/
theorem associatorInvHom_triangle (P : Bimodule C D) (Q : Bimodule D E) :
    (objectwiseQuasiIso C E).Q.map
      (((rightUnitHom P).tensor (Hom.id Q)).comp (associatorInvHom P (diagonal D) Q)) =
    (objectwiseQuasiIso C E).Q.map ((Hom.id P).tensor (leftUnitHom Q)) := by
  let I := diagonal D
  let L := (objectwiseQuasiIso C E).Q
  let a := unitEarlier P Q
  let b := unitLater P Q
  let u := unitEarlier P (I.tensor Q)
  let v := (Hom.id P).tensor ((Hom.id I).tensor (leftUnitHom Q))
  let w := unitMiddle P Q
  change L.map a = L.map b
  have hb : objectwiseQuasiIso C E b := id_tensor_leftUnitHom_quasiIso P Q
  have hu : objectwiseQuasiIso C E u := fun c e =>
    quasiIso_comp _ _ (rightUnitHom_tensor_id_quasiIso P (I.tensor Q) c e)
      (barAssocInv_quasiIso P I (I.tensor Q) c e)
  let _ : IsIso (L.map b) := (objectwiseQuasiIso C E).Q_inverts b hb
  let _ : IsIso (L.map u) := (objectwiseQuasiIso C E).Q_inverts u hu
  have mapComp {A B R : Bimodule C E} (f : Hom A B) (g : Hom B R) :
      L.map (g.comp f) = L.map f ≫ L.map g := L.map_comp f g
  have h₁ : L.map (b.comp v) = L.map (b.comp w) :=
    congrArg (fun f => L.map f) (unitLater_twice P Q)
  simp only [mapComp] at h₁
  have hvw : L.map v = L.map w := (cancel_mono (L.map b)).mp h₁
  have h₂ : L.map (a.comp u) = L.map (a.comp w) :=
    congrArg (fun f => L.map f) (unitEarlier_twice P Q)
  have h₃ : L.map (a.comp v) = L.map (b.comp u) :=
    congrArg (fun f => L.map f) (interchange_unitEvaluations P Q)
  simp only [mapComp, hvw] at h₂ h₃
  exact (cancel_epi (L.map u)).mp (h₂.trans h₃)

/-- The usual unit triangle in the localized category of bimodules
(F l.214–216, 299–311, 662–690). -/
theorem associatorHom_triangle (P : Bimodule C D) (Q : Bimodule D E) :
    (objectwiseQuasiIso C E).Q.map
      (((Hom.id P).tensor (leftUnitHom Q)).comp (associatorHom P (diagonal D) Q)) =
    (objectwiseQuasiIso C E).Q.map ((rightUnitHom P).tensor (Hom.id Q)) := by
  let I := diagonal D
  let L := (objectwiseQuasiIso C E).Q
  let α := associatorHom P I Q
  have h := congrArg (fun f => L.map α ≫ f) (associatorInvHom_triangle P Q)
  have mapComp {A B R : Bimodule C E} (f : Hom A B) (g : Hom B R) :
      L.map (g.comp f) = L.map f ≫ L.map g := L.map_comp f g
  change L.map α ≫ L.map (unitEarlier P Q) = L.map α ≫ L.map (unitLater P Q) at h
  rw [← mapComp, ← mapComp] at h
  change L.map ((((rightUnitHom P).tensor (Hom.id Q)).comp
    (associatorInvHom P I Q)).comp α) = L.map ((unitLater P Q).comp α) at h
  rw [Hom.comp_assoc, associatorInvHom_inv, Hom.comp_id] at h
  exact h.symm

end ExoticS4.Strict.Bimodule
