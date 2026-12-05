/-
Linear reassociation of strict bimodule bars, Route S K.0.
Paper F l.214-216, 662-690; X l.253-258.
-/
module
public import ExoticS4.Lib.Strict.BarComposeMap
/-!
# The underlying Fubini equivalence of two iterated bars

The ordered factors are the same in either parenthesization. `barAssocLinear`
constructs the equivalence of their total modules over any commutative ring.
Its reverse map inserts one entire inner string at the last factor of the
outer bar. The explicit inverse recursively distributes the finite-support
sums through each exterior arrow. Injectivity follows from this inverse;
surjectivity follows from a spanning argument on the two string lengths.

This is a preparatory algebraic result, not yet a dg associator: differential,
bidegree and exterior-action compatibility, and pentagon/triangle coherence,
remain to be proved. No such compatibility is assumed in the definitions.
-/

@[expose] public section
set_option maxSynthPendingDepth 16
namespace ExoticS4.Strict.Bimodule
open TensorProduct DirectSum DGCat DGCat.BarEndpoint
variable {k : Type} [CommRing k] {C D E F : DGCat k}

namespace BarReassociate

/-- Raw direct-sum module of a bar, independent of the right action. -/
abbrev Raw (P : Bimodule C D) (c : C.Obj) (X : D.Obj → GComplex k) :=
  ⨁ t : ℕ, ⨁ d : D.Obj, (X d).V ⊗[k] (barT (P.left c) t d).V

open Classical in
/-- Map the first family of factors in a raw bar. -/
noncomputable def rawMap (P : Bimodule C D) (c : C.Obj)
    {X X' : D.Obj → GComplex k} (g : ∀ d, (X d).V →ₗ[k] (X' d).V) :
    Raw P c X →ₗ[k] Raw P c X' :=
  DirectSum.lmap fun t => DirectSum.lmap fun d =>
    TensorProduct.map (g d) (LinearMap.id : (barT (P.left c) t d).V →ₗ[k] _)

open Classical in
/-- The raw lift is additive in the family of maps. -/
theorem rawMap_add (P : Bimodule C D) (c : C.Obj)
    {X X' : D.Obj → GComplex k} (g g' : ∀ d, (X d).V →ₗ[k] (X' d).V) :
    rawMap P c (g + g') = rawMap P c g + rawMap P c g' :=
  LinearMap.ext fun x => DFinsupp.ext fun t => DFinsupp.ext fun d => by
    simp only [rawMap, DirectSum.lmap_apply, Pi.add_apply,
      TensorProduct.map_add_left, LinearMap.add_apply]
    rfl

open Classical in
/-- The raw lift is linear in the family of maps. -/
theorem rawMap_smul (P : Bimodule C D) (c : C.Obj)
    {X X' : D.Obj → GComplex k} (r : k) (g : ∀ d, (X d).V →ₗ[k] (X' d).V) :
    rawMap P c (r • g) = r • rawMap P c g :=
  LinearMap.ext fun x => DFinsupp.ext fun t => DFinsupp.ext fun d => by
    simp only [rawMap, DirectSum.lmap_apply, Pi.smul_apply,
      TensorProduct.map_smul_left, LinearMap.smul_apply]
    rfl

open Classical in
/-- The first-factor lift as a linear map of parameter families. -/
noncomputable def rawMapLinear (P : Bimodule C D) (c : C.Obj)
    (X X' : D.Obj → GComplex k) :
    (∀ d, (X d).V →ₗ[k] (X' d).V) →ₗ[k] (Raw P c X →ₗ[k] Raw P c X') where
  toFun := rawMap P c
  map_add' := rawMap_add P c
  map_smul' := rawMap_smul P c

open Classical in
/-- A pure generator, with its bar length and cutting object specified. -/
noncomputable def rawGen (P : Bimodule C D) (c : C.Obj)
    (X : D.Obj → GComplex k) (t : ℕ) (d : D.Obj) :
    (X d).V →ₗ[k] (barT (P.left c) t d).V →ₗ[k] Raw P c X :=
  LinearMap.compr₂ (TensorProduct.mk k (X d).V (barT (P.left c) t d).V)
    (DirectSum.lof k ℕ (fun t => ⨁ d : D.Obj, (X d).V ⊗[k] (barT (P.left c) t d).V) t ∘ₗ
      DirectSum.lof k D.Obj (fun d => (X d).V ⊗[k] (barT (P.left c) t d).V) d)

open Classical in
/-- The first-factor lift on pure generators. -/
theorem rawMap_gen (P : Bimodule C D) (c : C.Obj)
    {X X' : D.Obj → GComplex k} (g : ∀ d, (X d).V →ₗ[k] (X' d).V)
    (t : ℕ) (d : D.Obj) (x : (X d).V) (v : (barT (P.left c) t d).V) :
    rawMap P c g (rawGen P c X t d x v) = rawGen P c X' t d (g d x) v := by
  change (DirectSum.lmap fun t => DirectSum.lmap fun d =>
    TensorProduct.map (g d) (LinearMap.id : (barT (P.left c) t d).V →ₗ[k] _))
      (DirectSum.lof k ℕ _ t (DirectSum.lof k D.Obj _ d (x ⊗ₜ v))) =
        DirectSum.lof k ℕ _ t (DirectSum.lof k D.Obj _ d (g d x ⊗ₜ v))
  rw [DirectSum.lmap_lof, DirectSum.lmap_lof, TensorProduct.map_tmul, LinearMap.id_apply]

open Classical in
/-- The first-factor lift preserves composition. -/
theorem rawMap_comp (P : Bimodule C D) (c : C.Obj)
    {X X' X'' : D.Obj → GComplex k}
    (g : ∀ d, (X' d).V →ₗ[k] (X'' d).V) (h : ∀ d, (X d).V →ₗ[k] (X' d).V) :
    rawMap P c g ∘ₗ rawMap P c h = rawMap P c (fun d => g d ∘ₗ h d) := by
  simp only [rawMap, ← DirectSum.lmap_comp, ← TensorProduct.map_comp, LinearMap.id_comp]

open Classical in
/-- Move an inner bar through a string of exterior arrows. No differential is used. -/
noncomputable def unnestT (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj) :
    ∀ (s : ℕ) (e : E.Obj), (barT ((P.tensor Q).left c) s e).V →ₗ[k]
      Raw P c (fun d => barT (Q.left d) s e)
  | 0, _ => LinearMap.id
  | s + 1, e =>
    show BarStepV E (barT ((P.tensor Q).left c) s) e →ₗ[k] _ from
      DirectSum.toModule k E.Obj _ fun e' => TensorProduct.lift
        (((rawMapLinear P c (fun d => barT (Q.left d) s e')
          (fun d => barT (Q.left d) (s + 1) e)).comp
            (LinearMap.pi fun d => barGen E (barT (Q.left d) s) e e')).compl₂
              (unnestT P Q c s e'))

open Classical in
/-- The recursive inverse preserves the leading exterior arrow. -/
theorem unnestT_gen (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj)
    (s : ℕ) (e e' : E.Obj) (g : (E.Hom e' e).V)
    (v : (barT ((P.tensor Q).left c) s e').V) :
    unnestT P Q c (s + 1) e (barGen E (barT ((P.tensor Q).left c) s) e e' g v) =
      rawMap P c (fun d => barGen E (barT (Q.left d) s) e e' g)
        (unnestT P Q c s e' v) := by
  change DirectSum.toModule k E.Obj _ _
    (DirectSum.lof k E.Obj (fun e' =>
      (E.Hom e' e).V ⊗[k] (barT ((P.tensor Q).left c) s e').V) e' (g ⊗ₜ v)) = _
  erw [DirectSum.toModule_lof, TensorProduct.lift.tmul]

open Classical in
/-- Insert a fixed final string into one layer of the inner bar. -/
noncomputable def assocInsert (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (t : ℕ) (d : D.Obj) :
    (barT (P.left c) t d).V →ₗ[k]
      (∀ e, (Q.obj d e).V →ₗ[k] (tensorObj P Q c e).V) :=
  LinearMap.pi fun e =>
    (LinearMap.compr₂ (layerGen (Q.right e) (barT (P.left c) t) d)
      (barLayerIncl (Q.right e) (P.left c) t)).flip

open Classical in
/-- Extend insertion along every string of the exterior bar. -/
noncomputable def assocPair (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (t : ℕ) (d : D.Obj) :
    (tensorObj Q R d f).V →ₗ[k] (barT (P.left c) t d).V →ₗ[k]
      (tensorObj (P.tensor Q) R c f).V :=
  ((barMapLinear false (R.right f) (Q.left d) ((P.tensor Q).left c)).comp
    (assocInsert P Q c t d)).flip

open Classical in
/-- Reassociate one layer of the source bar. -/
noncomputable def assocLayer (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (t : ℕ) :
    (barLayer ((Q.tensor R).right f) (P.left c) t).V →ₗ[k]
      (tensorObj (P.tensor Q) R c f).V :=
  show BarLayerV ((Q.tensor R).right f) (barT (P.left c) t) →ₗ[k] _ from
    DirectSum.toModule k D.Obj _ (fun d => TensorProduct.lift (assocPair P Q R c f t d))

open Classical in
/-- The linear reassociation from a right-associated bar to a left-associated bar. -/
noncomputable def assocV (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) :
    (tensorObj P (Q.tensor R) c f).V →ₗ[k] (tensorObj (P.tensor Q) R c f).V :=
  show (⨁ t : ℕ, (barLayer ((Q.tensor R).right f) (P.left c) t).V) →ₗ[k] _ from
    DirectSum.toModule k ℕ _ (assocLayer P Q R c f)

open Classical in
/-- Inserted strings span every iterated exterior-arrow module. -/
theorem assocInsert_spanning (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj)
    {N : Type} [AddCommGroup N] [Module k N] :
    ∀ (s : ℕ) (e : E.Obj) (g : (barT ((P.tensor Q).left c) s e).V →ₗ[k] N),
      (∀ (t : ℕ) (d : D.Obj) (v : (barT (P.left c) t d).V)
        (z : (barT (Q.left d) s e).V),
        g (mapT false (L := Q.left d) (L' := (P.tensor Q).left c)
          (assocInsert P Q c t d v) s e z) = 0) → g = 0 := by
  intro s
  induction s with
  | zero =>
    intro e g hg
    refine barTensor_ext fun t x => ?_
    suffices h : g ∘ₗ barLayerIncl (Q.right e) (P.left c) t = 0 from
      LinearMap.congr_fun h x
    exact layerW_ext fun d q v => hg t d v q
  | succ s ih =>
    intro e g hg
    refine barStep_ext fun e' h z => ?_
    refine LinearMap.congr_fun
      (ih e' (g ∘ₗ barGen E (barT ((P.tensor Q).left c) s) e e' h) ?_) z
    intro t d v w
    exact (congrArg g (mapStep_gen false
      (mapT false (L := Q.left d) (L' := (P.tensor Q).left c)
        (assocInsert P Q c t d v) s) e e' h w)).symm.trans
          (hg t d v (barGen E (barT (Q.left d) s) e e' h w))

open Classical in
/-- Unnesting undoes insertion on the exterior-arrow strings. -/
theorem unnestT_mapT (P : Bimodule C D) (Q : Bimodule D E)
    (c : C.Obj) (t : ℕ) (d : D.Obj) (v : (barT (P.left c) t d).V) :
    ∀ s e, unnestT P Q c s e ∘ₗ
        mapT false (L := Q.left d) (L' := (P.tensor Q).left c)
          (assocInsert P Q c t d v) s e =
      (rawGen P c (fun d => barT (Q.left d) s e) t d).flip v := by
  intro s
  induction s with
  | zero => intro e; rfl
  | succ s ih =>
    intro e
    refine barStep_ext fun e' g z => ?_
    erw [LinearMap.comp_apply, mapStep_gen, spar_false, unnestT_gen]
    erw [LinearMap.congr_fun (ih e') z, rawMap_gen]
    rfl

open Classical in
/-- Unnest a bar layer, keeping its leading right-module factor. -/
noncomputable def unnestLayer (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (s : ℕ) :
    (barLayer (R.right f) ((P.tensor Q).left c) s).V →ₗ[k]
      Raw P c (fun d => barLayer (R.right f) (Q.left d) s) :=
  show BarLayerV (R.right f) (barT ((P.tensor Q).left c) s) →ₗ[k] _ from
    DirectSum.toModule k E.Obj _ fun e => TensorProduct.lift
      (((rawMapLinear P c (fun d => barT (Q.left d) s e)
        (fun d => barLayer (R.right f) (Q.left d) s)).comp
          (LinearMap.pi fun d => layerGen (R.right f) (barT (Q.left d) s) e)).compl₂
            (unnestT P Q c s e))

open Classical in
/-- The explicit inverse, with its raw target module exposed for instance inference. -/
noncomputable def unnestV (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) :
    (tensorObj (P.tensor Q) R c f).V →ₗ[k] Raw P c (fun d => tensorObj Q R d f) :=
  show (⨁ s : ℕ, (barLayer (R.right f) ((P.tensor Q).left c) s).V) →ₗ[k]
      Raw P c (fun d => tensorObj Q R d f) from
    DirectSum.toModule k ℕ _ fun s =>
      (rawMap P c (fun d => barLayerIncl (R.right f) (Q.left d) s)).comp
        (unnestLayer P Q R c f s)

open Classical in
/-- Unnesting on a pure exterior-layer generator. -/
theorem unnestLayer_gen (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (s : ℕ) (e : E.Obj) (m : (R.obj e f).V)
    (z : (barT ((P.tensor Q).left c) s e).V) :
    unnestLayer P Q R c f s
        (layerGen (R.right f) (barT ((P.tensor Q).left c) s) e m z) =
      rawMap P c (fun d => layerGen (R.right f) (barT (Q.left d) s) e m)
        (unnestT P Q c s e z) := by
  change DirectSum.toModule k E.Obj _ _
    (DirectSum.lof k E.Obj (fun e =>
      (R.obj e f).V ⊗[k] (barT ((P.tensor Q).left c) s e).V) e (m ⊗ₜ z)) = _
  erw [DirectSum.toModule_lof, TensorProduct.lift.tmul]

open Classical in
/-- Unnesting raises neither of the two independent bar lengths. -/
theorem unnestV_incl (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (s : ℕ)
    (z : (barLayer (R.right f) ((P.tensor Q).left c) s).V) :
    unnestV P Q R c f (barLayerIncl (R.right f) ((P.tensor Q).left c) s z) =
      rawMap P c (fun d => barLayerIncl (R.right f) (Q.left d) s)
        (unnestLayer P Q R c f s z) := DirectSum.toModule_lof _ _ _

open Classical in
/-- Unnesting undoes insertion on each exterior layer. -/
theorem unnestLayer_mapLayer (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (t : ℕ) (d : D.Obj) (v : (barT (P.left c) t d).V)
    (s : ℕ) :
    unnestLayer P Q R c f s ∘ₗ
        mapLayer false (R.right f) (L := Q.left d) (L' := (P.tensor Q).left c)
          (assocInsert P Q c t d v) s =
      (rawGen P c (fun d => barLayer (R.right f) (Q.left d) s) t d).flip v :=
  layerW_ext fun e m z => by
    erw [LinearMap.comp_apply, mapLayerW_gen, par_false, unnestLayer_gen,
      LinearMap.congr_fun (unnestT_mapT P Q c t d v s e) z, rawMap_gen]
    rfl

open Classical in
/-- Unnesting undoes insertion on the complete exterior bar. -/
theorem unnestV_mapV (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (t : ℕ) (d : D.Obj) (v : (barT (P.left c) t d).V) :
    unnestV P Q R c f ∘ₗ barMapV false (R.right f)
        (L := Q.left d) (L' := (P.tensor Q).left c) (assocInsert P Q c t d v) =
      (rawGen P c (fun d => tensorObj Q R d f) t d).flip v :=
  barTensor_ext fun s y => by
    erw [LinearMap.comp_apply, barMapV_incl, unnestV_incl,
      LinearMap.congr_fun (unnestLayer_mapLayer P Q R c f t d v s) y, rawMap_gen]
    rfl

open Classical in
/-- Reassociation restricts to the prescribed source layer. -/
theorem assocV_incl (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (t : ℕ)
    (x : (barLayer ((Q.tensor R).right f) (P.left c) t).V) :
    assocV P Q R c f (barLayerIncl ((Q.tensor R).right f) (P.left c) t x) =
      assocLayer P Q R c f t x := DirectSum.toModule_lof _ _ _

open Classical in
/-- Reassociation on a pure source-layer generator. -/
theorem assocLayer_gen (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (t : ℕ) (d : D.Obj)
    (y : (tensorObj Q R d f).V) (v : (barT (P.left c) t d).V) :
    assocLayer P Q R c f t (layerGen ((Q.tensor R).right f) (barT (P.left c) t) d y v) =
      assocPair P Q R c f t d y v := by
  change DirectSum.toModule k D.Obj _ _
    (DirectSum.lof k D.Obj (fun d =>
      (tensorObj Q R d f).V ⊗[k] (barT (P.left c) t d).V) d (y ⊗ₜ v)) = _
  erw [DirectSum.toModule_lof, TensorProduct.lift.tmul]

open Classical in
/-- The explicit unnesting map is a left inverse. -/
theorem unnestV_assocV (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) :
    unnestV P Q R c f ∘ₗ assocV P Q R c f = LinearMap.id := by
  refine barTensor_ext fun t x => ?_
  refine (congrArg (unnestV P Q R c f) (assocV_incl P Q R c f t x)).trans ?_
  suffices h : unnestV P Q R c f ∘ₗ assocLayer P Q R c f t =
      barLayerIncl ((Q.tensor R).right f) (P.left c) t from LinearMap.congr_fun h x
  refine layerW_ext fun d y v => ?_
  erw [LinearMap.comp_apply, assocLayer_gen]
  exact LinearMap.congr_fun (unnestV_mapV P Q R c f t d v) y

open Classical in
/-- The ordered-factor formula for the linear reassociation. -/
theorem assocV_gen (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (t : ℕ) (d : D.Obj) (s : ℕ) (e : E.Obj)
    (m : (R.obj e f).V) (q : (barT (Q.left d) s e).V) (v : (barT (P.left c) t d).V) :
    assocV P Q R c f (barLayerIncl ((Q.tensor R).right f) (P.left c) t
      (layerGen ((Q.tensor R).right f) (barT (P.left c) t) d
        (barLayerIncl (R.right f) (Q.left d) s
          (layerGen (R.right f) (barT (Q.left d) s) e m q)) v)) =
    barLayerIncl (R.right f) ((P.tensor Q).left c) s
      (layerGen (R.right f) (barT ((P.tensor Q).left c) s) e m
        (mapT false (L := Q.left d) (L' := (P.tensor Q).left c)
          (assocInsert P Q c t d v) s e q)) :=
  by
    erw [assocV_incl, assocLayer_gen]
    change barMapV false (R.right f) (L := Q.left d) (L' := (P.tensor Q).left c)
      (assocInsert P Q c t d v)
        (barLayerIncl (R.right f) (Q.left d) s
          (layerGen (R.right f) (barT (Q.left d) s) e m q)) = _
    erw [barMapV_incl, mapLayerW_gen, par_false]

open Classical in
/-- Every linear map annihilating the reassociation vanishes. -/
theorem assocV_cokernel (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) {N : Type} [AddCommGroup N] [Module k N]
    (g : (tensorObj (P.tensor Q) R c f).V →ₗ[k] N)
    (hg : g ∘ₗ assocV P Q R c f = 0) : g = 0 := by
  refine barTensor_ext fun s x => ?_
  suffices h : g ∘ₗ barLayerIncl (R.right f) ((P.tensor Q).left c) s = 0 from
    LinearMap.congr_fun h x
  refine layerW_ext fun e m z => ?_
  suffices h : (g ∘ₗ barLayerIncl (R.right f) ((P.tensor Q).left c) s) ∘ₗ
      layerGen (R.right f) (barT ((P.tensor Q).left c) s) e m = 0 from
    LinearMap.congr_fun h z
  refine assocInsert_spanning P Q c s e _ ?_
  intro t d v q
  exact (congrArg g (assocV_gen P Q R c f t d s e m q v)).symm.trans
    (LinearMap.congr_fun hg _)

open Classical in
/-- The reassociation is surjective, by the spanning criterion. -/
theorem assocV_surjective (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) : Function.Surjective (assocV P Q R c f) := by
  apply LinearMap.range_eq_top.mp
  apply LinearMap.range_eq_top_of_cancel
  intro u v huv
  apply sub_eq_zero.mp
  apply assocV_cokernel P Q R c f
  rw [LinearMap.sub_comp, huv, sub_self]

open Classical in
/-- The reassociation is injective, by its explicit left inverse. -/
theorem assocV_injective (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) : Function.Injective (assocV P Q R c f) :=
  fun x y h => (LinearMap.congr_fun (unnestV_assocV P Q R c f) x).symm.trans
    ((congrArg (unnestV P Q R c f) h).trans
      (LinearMap.congr_fun (unnestV_assocV P Q R c f) y))

end BarReassociate

open Classical in
/-- The linear Fubini equivalence underlying the bar associator. This is an equivalence
of total modules; its differential and grading compatibility remain separate obligations
(F l.214-216, 662-690). -/
noncomputable def barAssocLinear (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) :
    (tensorObj (P.tensor Q) R c f).V ≃ₗ[k] (tensorObj P (Q.tensor R) c f).V :=
  (LinearEquiv.ofBijective (BarReassociate.assocV P Q R c f)
    ⟨BarReassociate.assocV_injective P Q R c f,
      BarReassociate.assocV_surjective P Q R c f⟩).symm

end ExoticS4.Strict.Bimodule
