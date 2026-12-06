/-
Coherence of two-sided bar reassociation, Route S K.0.
Paper F lines 214–216, 299–311, 662–690; X lines 253–258.
-/
module

public import ExoticS4.Lib.Strict.BarReassociate

/-!
# Coherence of bar reassociation

The inverse associator inserts the earlier bar at the coefficient of the later
bar. This description on generators computes the naturality square and both
paths around the pentagon, keeping every middle arrow and both exterior actions.
-/

@[expose] public section

namespace ExoticS4.Strict.Bimodule

open DGCat DGCat.BarEndpoint BarReassociate

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [CommRing k] {C D E F G : DGCat k}

/-- An element in the specified length and endpoint summand of a composite.
The left input can contain an arbitrary string of shifted arrows. -/
noncomputable def tensorWord (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (e : E.Obj) (s : ℕ) (d : D.Obj)
    (q : (Q.obj d e).V) (p : (barT (P.left c) s d).V) : (tensorObj P Q c e).V :=
  barLayerIncl (Q.right e) (P.left c) s
    (layerGen (Q.right e) (barT (P.left c) s) d q p)

/-- The composite is spanned by the tensor generators of its length summands. -/
theorem tensorWord_ext {P : Bimodule C D} {Q : Bimodule D E} {c : C.Obj} {e : E.Obj}
    {V : Type} [AddCommGroup V] [Module k V] {a b : (tensorObj P Q c e).V →ₗ[k] V}
    (h : ∀ s d q p, a (tensorWord P Q c e s d q p) =
      b (tensorWord P Q c e s d q p)) : a = b :=
  barTensor_ext fun s x =>
    LinearMap.congr_fun
      (layerW_ext (f := a ∘ₗ barLayerIncl (Q.right e) (P.left c) s)
        (g := b ∘ₗ barLayerIncl (Q.right e) (P.left c) s) (h s)) x

private theorem barMaps_gen {M M' : D.RightModule} {L L' : D.LeftModule}
    (φ : L.Hom L') (ψ : M.Hom M') (s : ℕ) (d : D.Obj)
    (q : (M.obj d).V) (p : (barT L s d).V) :
    (barMapRight ψ L').f ((barMap M φ).f
      (barLayerIncl M L s (layerGen M (barT L s) d q p))) =
      barLayerIncl M' L' s (layerGen M' (barT L' s) d ((ψ.app d).f q)
        (mapT false (fun d' => (φ.app d').f) s d p)) := by
  change barMapRV ψ L' (barMapV false M (fun d' => (φ.app d').f)
    (barLayerIncl M L s (layerGen M (barT L s) d q p))) = _
  rw [barMapV_incl]
  change barMapRV ψ L' (barLayerIncl M L' s
    (mapLayerW false M (mapT false (L := L) (L' := L') (fun d' => (φ.app d').f) s)
      (layerGen M (barT L s) d q p))) = _
  erw [mapLayerW_gen, barMapRV_incl, mapRLayerW_gen]
  exact congrArg
    (fun m => barLayerIncl M' L' s
      (layerGen M' (barT L' s) d ((ψ.app d).f m) (mapT false (fun d' => (φ.app d').f) s d p)))
    (par_false (M.obj d) q)

/-- The map on a composite changes the two coefficients and preserves the middle word. -/
theorem Hom.tensor_word {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Hom P P') (ψ : Hom Q Q') (c : C.Obj) (e : E.Obj) (s : ℕ) (d : D.Obj)
    (q : (Q.obj d e).V) (p : (barT (P.left c) s d).V) :
    ((φ.tensor ψ).app c e).f (tensorWord P Q c e s d q p) =
      tensorWord P' Q' c e s d ((ψ.app d e).f q)
        (mapT false (L := P.left c) (L' := P'.left c) (fun d' => (φ.app c d').f) s d p) :=
  barMaps_gen (φ.left c) (ψ.right e) s d q p

private theorem mapT_congr {L L' : D.LeftModule} {φ ψ : ∀ d, (L.obj d).V →ₗ[k] (L'.obj d).V}
    (h : ∀ d x, φ d x = ψ d x) :
    ∀ s d x, mapT false (L := L) (L' := L') φ s d x = mapT false (L := L) (L' := L') ψ s d x
  | 0, d, x => h d x
  | s + 1, d, x => mapStep_congr false (mapT_congr h s) d x

private theorem comp_app {P Q R : Bimodule C D} (φ : Hom Q R) (ψ : Hom P Q)
    (c : C.Obj) (d : D.Obj) (x : (P.obj c d).V) :
    ((φ.comp ψ).app c d).f x = (φ.app c d).f ((ψ.app c d).f x) := rfl

private theorem id_app (P : Bimodule C D) (c : C.Obj) (d : D.Obj) (x : (P.obj c d).V) :
    ((Hom.id P).app c d).f x = x := rfl

private theorem mapT_idHom (P : Bimodule C D) (c : C.Obj) (s : ℕ) (d : D.Obj)
    (p : (barT (P.left c) s d).V) :
    mapT false (L := P.left c) (L' := P.left c) (fun d' => ((Hom.id P).app c d').f) s d p = p :=
  mapT_id (L := P.left c) s d p

/-- Reassociation of two individual words, retaining their full ordered tails. -/
theorem associatorInv_word (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (t : ℕ) (d : D.Obj) (s : ℕ) (e : E.Obj)
    (r : (R.obj e f).V) (q : (barT (Q.left d) s e).V) (p : (barT (P.left c) t d).V) :
    ((associatorInvHom P Q R).app c f).f
      (tensorWord P (Q.tensor R) c f t d (tensorWord Q R d f s e r q) p) =
    tensorWord (P.tensor Q) R c f s e r
      (mapT false (L := Q.left d) (L' := (P.tensor Q).left c) (assocInsert P Q c t d p) s e q) :=
  assocV_gen P Q R c f t d s e r q p

/-- Naturality of inverse dg reassociation in all three coefficients (K.0). -/
theorem associatorInvHom_natural
    {P P' : Bimodule C D} {Q Q' : Bimodule D E} {R R' : Bimodule E F}
    (φ : Hom P P') (ψ : Hom Q Q') (χ : Hom R R') :
    (associatorInvHom P' Q' R').comp (φ.tensor (ψ.tensor χ)) =
      ((φ.tensor ψ).tensor χ).comp (associatorInvHom P Q R) := by
  refine Hom.ext fun c f x => LinearMap.congr_fun (tensorWord_ext fun t d y p => ?_) x
  refine LinearMap.congr_fun (tensorWord_ext
    (a := (((associatorInvHom P' Q' R').comp (φ.tensor (ψ.tensor χ))).app c f).f ∘ₗ
      (assocInsert P (Q.tensor R) c t d p f))
    (b := ((((φ.tensor ψ).tensor χ).comp (associatorInvHom P Q R)).app c f).f ∘ₗ
      (assocInsert P (Q.tensor R) c t d p f)) (fun s e r q => ?_)) y
  let w := tensorWord P (Q.tensor R) c f t d (tensorWord Q R d f s e r q) p
  change (((associatorInvHom P' Q' R').comp (φ.tensor (ψ.tensor χ))).app c f).f w =
      ((((φ.tensor ψ).tensor χ).comp (associatorInvHom P Q R)).app c f).f w
  simp only [w, comp_app, Hom.tensor_word, associatorInv_word, mapT_comp]
  refine congrArg (tensorWord (P'.tensor Q') R' c f s e ((χ.app e f).f r)) ?_
  refine mapT_congr (fun e' q' => ?_) s e q
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  exact (Hom.tensor_word φ ψ c e' t d q' p).symm

/-- The dg reassociation is natural in all three coefficients (K.0). -/
theorem associatorHom_natural
    {P P' : Bimodule C D} {Q Q' : Bimodule D E} {R R' : Bimodule E F}
    (φ : Hom P P') (ψ : Hom Q Q') (χ : Hom R R') :
    (associatorHom P' Q' R').comp ((φ.tensor ψ).tensor χ) =
      (φ.tensor (ψ.tensor χ)).comp (associatorHom P Q R) := by
  calc
    _ = ((associatorHom P' Q' R').comp
          (((φ.tensor ψ).tensor χ).comp (associatorInvHom P Q R))).comp
        (associatorHom P Q R) := by
          rw [Hom.comp_assoc, Hom.comp_assoc, associatorInvHom_inv, Hom.comp_id]
    _ = _ := by
      rw [← associatorInvHom_natural, ← Hom.comp_assoc (associatorHom P' Q' R'),
        associatorHom_inv, Hom.id_comp]

/-- Both sequences of insertions agree before passing to homotopy or cohomology (K.0). -/
theorem associatorInvHom_pentagon (P : Bimodule C D) (Q : Bimodule D E)
    (R : Bimodule E F) (S : Bimodule F G) :
    (associatorInvHom (P.tensor Q) R S).comp (associatorInvHom P Q (R.tensor S)) =
      ((associatorInvHom P Q R).tensor (Hom.id S)).comp
        ((associatorInvHom P (Q.tensor R) S).comp
          ((Hom.id P).tensor (associatorInvHom Q R S))) := by
  let a := (associatorInvHom (P.tensor Q) R S).comp (associatorInvHom P Q (R.tensor S))
  let b := ((associatorInvHom P Q R).tensor (Hom.id S)).comp
    ((associatorInvHom P (Q.tensor R) S).comp ((Hom.id P).tensor (associatorInvHom Q R S)))
  refine Hom.ext fun c g x => LinearMap.congr_fun (tensorWord_ext fun t d y p => ?_) x
  refine LinearMap.congr_fun (tensorWord_ext
    (a := (a.app c g).f ∘ₗ assocInsert P (Q.tensor (R.tensor S)) c t d p g)
    (b := (b.app c g).f ∘ₗ assocInsert P (Q.tensor (R.tensor S)) c t d p g)
    (fun s e z q => ?_)) y
  refine LinearMap.congr_fun (tensorWord_ext
    (a := (a.app c g).f ∘ₗ assocInsert P (Q.tensor (R.tensor S)) c t d p g ∘ₗ
      assocInsert Q (R.tensor S) d s e q g)
    (b := (b.app c g).f ∘ₗ assocInsert P (Q.tensor (R.tensor S)) c t d p g ∘ₗ
      assocInsert Q (R.tensor S) d s e q g)
    (fun u f w r => ?_)) z
  let v := tensorWord P (Q.tensor (R.tensor S)) c g t d
    (tensorWord Q (R.tensor S) d g s e (tensorWord R S e g u f w r) q) p
  change (a.app c g).f v = (b.app c g).f v
  simp only [a, b, v, comp_app, Hom.tensor_word, associatorInv_word, id_app, mapT_idHom, mapT_comp]
  refine congrArg (tensorWord ((P.tensor Q).tensor R) S c g u f w) ?_
  refine mapT_congr (fun f' r' => ?_) u f r
  change _ = ((associatorInvHom P Q R).app c f').f
    (tensorWord P (Q.tensor R) c f' t d (tensorWord Q R d f' s e r' q) p)
  exact (associatorInv_word P Q R c f' t d s e r' q p).symm

private theorem comp_cancel {P Q R : Bimodule C D}
    {a : Hom P Q} {a' : Hom Q P} {b : Hom Q R} {b' : Hom R Q}
    (ha : a.comp a' = Hom.id Q) (hb : b.comp b' = Hom.id R) :
    (b.comp a).comp (a'.comp b') = Hom.id R := by
  rw [Hom.comp_assoc, ← Hom.comp_assoc a a' b', ha, Hom.id_comp, hb]

/-- The pentagon for dg bar composition. Its two sides are equal strict bimodule maps,
so the pentagon homotopy can be taken to be zero (F l.299–311, 662–690). -/
theorem associatorHom_pentagon (P : Bimodule C D) (Q : Bimodule D E)
    (R : Bimodule E F) (S : Bimodule F G) :
    (associatorHom P Q (R.tensor S)).comp (associatorHom (P.tensor Q) R S) =
      ((Hom.id P).tensor (associatorHom Q R S)).comp
        ((associatorHom P (Q.tensor R) S).comp
          ((associatorHom P Q R).tensor (Hom.id S))) := by
  let a := (associatorHom P Q (R.tensor S)).comp (associatorHom (P.tensor Q) R S)
  let b := ((Hom.id P).tensor (associatorHom Q R S)).comp
    ((associatorHom P (Q.tensor R) S).comp ((associatorHom P Q R).tensor (Hom.id S)))
  let a' := (associatorInvHom (P.tensor Q) R S).comp (associatorInvHom P Q (R.tensor S))
  let b' := ((associatorInvHom P Q R).tensor (Hom.id S)).comp
    ((associatorInvHom P (Q.tensor R) S).comp ((Hom.id P).tensor (associatorInvHom Q R S)))
  have ha : a.comp a' = Hom.id _ :=
    comp_cancel (associatorHom_inv _ _ _) (associatorHom_inv _ _ _)
  have hb : b'.comp b = Hom.id _ := by
    dsimp only [b', b]
    rw [← Hom.comp_assoc ((Hom.id P).tensor (associatorHom Q R S))]
    apply comp_cancel
    · apply comp_cancel
      · rw [Hom.tensor_comp, Hom.id_comp, associatorInvHom_inv, Hom.tensor_id]
      · exact associatorInvHom_inv _ _ _
    · rw [Hom.tensor_comp, associatorInvHom_inv, Hom.id_comp, Hom.tensor_id]
  change a = b
  calc
    a = a.comp (b'.comp b) := by rw [hb, Hom.comp_id]
    _ = (a.comp a').comp b := by
      rw [show a' = b' from associatorInvHom_pentagon P Q R S]
      exact (Hom.comp_assoc a b' b).symm
    _ = b := by rw [ha, Hom.id_comp]

end ExoticS4.Strict.Bimodule
