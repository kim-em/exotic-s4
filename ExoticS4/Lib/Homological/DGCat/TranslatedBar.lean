module

public import ExoticS4.Lib.Homological.DGCat.CommonDiagonal
public import ExoticS4.Lib.Homological.DGCat.SheetProjector
public import ExoticS4.Lib.Homological.DGCat.CohomologyBar
public import ExoticS4.Lib.Homological.DGCat.DualNumbers
public import ExoticS4.Lib.Gluing.SweepAlgebra.SheetTranslation

/-! # Marked words and arrow graphs under translation (X l.7997–8014, l.8081–8087) -/

@[expose] public section

namespace ExoticS4.DGCat

open GComplex Strict TensorProduct

variable {k : Type} [CommRing k] {C D C' D' : DGCat k}

/-- The bar map applies the collar functor to the marked letter and the two
coefficient maps to the incident banks (X l.7997–8001). Its chain identity
uses both end actions, by the naturality hypotheses on the coefficient maps. -/
theorem DGFunctor.pushBarTensor_crossingWord (F : DGFunctor C D)
    {M : C.RightModule} {N : D.RightModule} (v : M.Hom (F.restrictRight N))
    {L : C.LeftModule} {K : D.LeftModule} (w : L.Hom (F.restrictLeft K))
    {a b : C.Obj} (m : (M.obj b).V) (s : (C.Hom a b).V) (x : (L.obj a).V) :
    (F.pushBarTensor v w).f (crossingWord M L m s x) =
      crossingWord N K ((v.app b).f m) ((F.map a b).f s) ((w.app a).f x) := by
  unfold crossingWord
  erw [F.pushBarTensor_incl v w 1, F.pushBarLayer_gen v w 1,
    F.pushBarT_gen w 0, GComplex.Hom.sgn_apply]
  rfl

/-- Reduce the split coefficients at both ends. In particular the marked
length-one letter reduces at the same objects as its two absorptions
(X l.7997–8001). -/
def RightModule.reduceDualNumbers (M : C.RightModule) :
    M.dualNumbers.Hom ((C.dualNumbersReduce).restrictRight M) where
  app _ := GComplex.Hom.fst _ _
  natural _ _ _ _ := rfl

/-- Reduce the split coefficients at the covariant end (X l.7997–8001). -/
def LeftModule.reduceDualNumbers (L : C.LeftModule) :
    L.dualNumbers.Hom ((C.dualNumbersReduce).restrictLeft L) where
  app _ := GComplex.Hom.fst _ _
  natural _ _ _ _ := rfl

/-- Reduction of the split two-sided bar, viewed over the original ground ring.
The full differential and both incident actions are retained in this map
(X l.7997–8001). -/
noncomputable def reduceSplitBar (M : C.RightModule) (L : C.LeftModule) :
    GComplex.Hom (barTensor M.dualNumbers L.dualNumbers) (barTensor M L) :=
  C.dualNumbersReduce.pushBarTensor M.reduceDualNumbers L.reduceDualNumbers

/-- This includes the two infinitesimal terms of either translated letter
`t₀ + ηt₁` or `t₁ + 2ηt₂` by taking the first coordinate (X l.5467–5469). -/
theorem reduceSplitBar_crossingWord (M : C.RightModule) (L : C.LeftModule)
    {a b : C.Obj} (m : (M.obj b).dualNumbers.V)
    (s : (C.Hom a b).dualNumbers.V) (x : (L.obj a).dualNumbers.V) :
    (reduceSplitBar M L).f (crossingWord M.dualNumbers L.dualNumbers m s x) =
      crossingWord M L m.1 s.1 x.1 :=
  C.dualNumbersReduce.pushBarTensor_crossingWord M.reduceDualNumbers L.reduceDualNumbers m s x

/-- Both actions on the unit of the restricted diagonal read the placed
collar morphism (X l.7997–8001). -/
theorem DGFunctor.restrictedDiagonal_unit_actions (F : DGFunctor C D) (b : C.Obj)
    (s : (C.Hom b b).V) :
    let u := D.id (F.obj b)
    (F.restrictedDiagonal.left b).actL b b s u = (F.map b b).f s ∧
      (F.restrictedDiagonal.right b).actR b b u s = (F.map b b).f s :=
  ⟨D.compL_id _ _ _, D.id_compL _ _ _⟩

/-- On the arrow graph the two endpoint sheet actions agree once the arrow
carries the source projector to the central target family (X l.8081–8087).
The target centrality uses every Hom corner. -/
theorem DGFunctor.graph_sheet_action (F : DGFunctor C D)
    (p : ∀ a, (C.Hom a a).H) (q : ∀ b, (D.Hom b b).H)
    (hq : ∀ b d (ξ : (D.Hom b d).H),
      (D.comp b d d).mapH₂ (q d) ξ = (D.comp b b d).mapH₂ ξ (q b))
    (hF : ∀ a, (F.map a a).mapH (p a) = q (F.obj a))
    (a : C.Obj) (d : D.Obj) (ξ : ((Bimodule.ofFunctor F).obj a d).H) :
    ((Bimodule.ofFunctor F).act a d d).mapH₂ (q d) ξ =
      (((Bimodule.ofFunctor F).right d).act a a).mapH₂ ξ (p a) :=
  calc
    _ = (D.comp (F.obj a) (F.obj a) d).mapH₂ ξ (q (F.obj a)) := hq (F.obj a) d ξ
    _ = (D.comp (F.obj a) (F.obj a) d).mapH₂ ξ ((F.map a a).mapH (p a)) :=
      congrArg ((D.comp (F.obj a) (F.obj a) d).mapH₂ ξ) (hF a).symm
    _ = _ := by
      have h := GComplex.Hom.mapH₂_natural (((Bimodule.ofFunctor F).right d).act a a)
        (D.comp (F.obj a) (F.obj a) d) (GComplex.Hom.id _) (F.map a a)
        (GComplex.Hom.id _) (fun _ _ => rfl) ξ (p a)
      exact ((GComplex.Hom.mapH_id _ _).symm.trans (h.trans
        (congrArg (fun z => (D.comp (F.obj a) (F.obj a) d).mapH₂ z
          ((F.map a a).mapH (p a))) (GComplex.Hom.mapH_id _ ξ)))).symm

/-- The ring on total cohomology of an endomorphism complex. -/
@[instance_reducible] noncomputable def cohEndRing (C : DGCat k) (a : C.Obj) :
    Ring (C.Hom a a).H :=
  let H := C.cohomologyCategory
  { __ := (inferInstance : AddCommGroup (C.Hom a a).H)
    mul x y := H.compL a a a x y
    one := H.id a
    mul_assoc x y z := H.compL_assoc a a a a z y x
    one_mul := H.id_compL a a
    mul_one := H.compL_id a a
    mul_zero x := (H.compL a a a x).map_zero
    zero_mul x := LinearMap.map_zero₂ (H.compL a a a) x
    left_distrib x y z := (H.compL a a a x).map_add y z
    right_distrib x y z := LinearMap.map_add₂ (H.compL a a a) x y z }

theorem cohEnd_mul (C : DGCat k) (a : C.Obj) (x y : (C.Hom a a).H) :
    letI := cohEndRing C a
    x * y = (C.comp a a a).mapH₂ x y :=
  (C.comp a a a).cohomologyTensor_tmul x y

/-- The map on cohomological endomorphism rings of a dg functor. -/
noncomputable def cohEndMap (F : DGFunctor C D) (a : C.Obj) :
    letI := cohEndRing C a
    letI := cohEndRing D (F.obj a)
    (C.Hom a a).H →+* (D.Hom (F.obj a) (F.obj a)).H :=
  letI := cohEndRing C a
  letI := cohEndRing D (F.obj a)
  { toFun := (F.map a a).mapH
    map_one' := ((F.map a a).mapH_cls _ (C.id_closed a)).trans
      (GComplex.cls_congr _ _ _ (F.map_id a))
    map_zero' := map_zero _
    map_add' := map_add _
    map_mul' x y := by
      rw [cohEnd_mul, cohEnd_mul]
      exact Hom.mapH₂_natural _ _ (F.map a a) (F.map a a) (F.map a a)
        (fun x y => F.map_comp a a a y x) x y }

/-- At the marked end, the lifted sheet is determined by the reduced image
and a square-zero cohomological kernel (X l.8050–8053, l.8086–8087).
The coefficient-sequence repair of S3-06 supplies this kernel condition. -/
theorem DGFunctor.map_sheet_of_reduction {E : DGCat k}
    (F : DGFunctor C D) (R : DGFunctor D E) (a : C.Obj)
    (p : (C.Hom a a).H) (q : (D.Hom (F.obj a) (F.obj a)).H)
    (hp : (C.comp a a a).mapH₂ p p = p)
    (hq : (D.comp (F.obj a) (F.obj a) (F.obj a)).mapH₂ q q = q)
    (central : ∀ x, (D.comp (F.obj a) (F.obj a) (F.obj a)).mapH₂ q x =
      (D.comp (F.obj a) (F.obj a) (F.obj a)).mapH₂ x q)
    (kernel : ∀ x, (R.map (F.obj a) (F.obj a)).mapH x = 0 →
      (D.comp (F.obj a) (F.obj a) (F.obj a)).mapH₂ x x = 0)
    (reduction :
      (R.map (F.obj a) (F.obj a)).mapH ((F.map a a).mapH p) =
        (R.map (F.obj a) (F.obj a)).mapH q) :
    (F.map a a).mapH p = q :=
  let b := F.obj a
  letI := cohEndRing C a
  letI := cohEndRing D b
  letI := cohEndRing E (R.obj b)
  SweepAlgebra.map_sheetProjector_of_reduction (cohEndMap R b)
    (fun x hx => (cohEnd_mul _ _ x x).trans (kernel x hx))
    (cohEndMap F a) ((cohEnd_mul _ _ p p).trans hp) ((cohEnd_mul _ _ q q).trans hq)
    (fun x => (cohEnd_mul _ _ q x).trans ((central x).trans (cohEnd_mul _ _ x q).symm))
    reduction

/-- Apply the reduction test to the arrow graph, including Hom corners at
objects outside the image of the arrow (X l.8081–8087). Use the same target
family for translation after the ordinary arrow and for the translated arrow
after source translation. -/
theorem DGFunctor.graph_sheet_of_reduction {E : DGCat k}
    (F : DGFunctor C D) (R : DGFunctor D E)
    (p : ∀ a, (C.Hom a a).H) (q : ∀ b, (D.Hom b b).H)
    (hp : ∀ a, (C.comp a a a).mapH₂ (p a) (p a) = p a)
    (hq : ∀ b, (D.comp b b b).mapH₂ (q b) (q b) = q b)
    (central : ∀ b d (x : (D.Hom b d).H),
      (D.comp b d d).mapH₂ (q d) x = (D.comp b b d).mapH₂ x (q b))
    (kernel : ∀ b x, (R.map b b).mapH x = 0 → (D.comp b b b).mapH₂ x x = 0)
    (reduction : ∀ a,
      (R.map (F.obj a) (F.obj a)).mapH ((F.map a a).mapH (p a)) =
        (R.map (F.obj a) (F.obj a)).mapH (q (F.obj a)))
    (a : C.Obj) (d : D.Obj) (x : ((Bimodule.ofFunctor F).obj a d).H) :
    ((Bimodule.ofFunctor F).act a d d).mapH₂ (q d) x =
      (((Bimodule.ofFunctor F).right d).act a a).mapH₂ x (p a) :=
  F.graph_sheet_action p q central
    (fun b => F.map_sheet_of_reduction R b (p b) (q (F.obj b)) (hp b) (hq (F.obj b))
      (central (F.obj b) (F.obj b)) (kernel (F.obj b)) (reduction b)) a d x

/-- The coefficient reduction of the split diagram has square-zero kernel
on Hom cohomology (X l.7737–7745, l.8086–8087). -/
theorem dualNumbersReduce_coh_squareZero (D : DGCat k) (a : D.Obj)
    (x : (D.dualNumbers.Hom a a).H) (hx : (D.dualNumbersReduce.map a a).mapH x = 0) :
    (D.dualNumbers.comp a a a).mapH₂ x x = 0 :=
  GComplex.Hom.dualNumbers₂_mapH₂_eq_zero (D.comp a a a) hx hx

end ExoticS4.DGCat
