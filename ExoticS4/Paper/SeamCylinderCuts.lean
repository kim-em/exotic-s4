module

public import ExoticS4.Paper.SeamVolumeCap
public import ExoticS4.Paper.FramedCapSlide
public import ExoticS4.Lib.Annular.SignedFillingAction
public import ExoticS4.Lib.Annular.MovingApertureFamilies

/-!
# From local disk cuts to the two actions of the same geometric sheet

X 6498–6523, 8096–8127. Horizontal cutting supplies a labelled disk and
the contraction with its exterior. In an expansion each summand retains its
own exterior. Evaluate the signed movie on a representative of the split
input. The disk theorem identifies that class with the ordinary labelled
value *before* seam placement. On the page the comparison is made on the
original face acting on the original empty filling.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.SeamVolume

open DGCat
open scoped TensorProduct

variable {k : Type} [Field k]

/-- A term of a horizontal cut. Its open exterior contracts the cut ball
into a specified coefficient space. Constructing this exterior for the
geometric torus cylinder is an input (X 6500–6506, 8121–8123). -/
structure DiskCut (G : DerivedGluingTheory k) (V : Type) [AddCommGroup V] [Module k V] where
  /-- Output of the cut ball. -/
  link : FramedLink
  /-- Ordinary labels of all the holes of the ball. -/
  ball : BallFilling G.lasagna.algebra.H link
  /-- Exterior contraction on signed closed states. -/
  exterior : G.marking.evaluator.signed.linkHomology link →ₗ[k] V

namespace DiskCut

variable {G : DerivedGluingTheory k} {V : Type} [AddCommGroup V] [Module k V] (d : DiskCut G V)

/-- The split input complex for this particular horizontal cut. -/
abbrev split := G.marking.evaluator.signed.linkComplex (G.marking.evaluator.inputs d.ball.link)

/-- The tensor of the given ordinary labels in the split disk input. -/
def state : d.split.H :=
  G.marking.evaluator.states d.ball.link (⨂ₜ[k] i, G.marking.label _ (d.ball.label i))

/-- Value using the ordinary labelled ball and its marked exterior
(X 6503–6506, 8121–8123). -/
def ordinary := d.exterior (G.marking.label _ (G.lasagna.algebra.ev d.ball))

/-- The normalized disk cylinder of this particular cut, including its
quantum shift and the split input diagram (F 578–586, 1272–1302). -/
abbrev action := G.marking.cylinderAction (G.marking.evaluator.exterior d.ball.geometry)

open CategoryTheory Annular.MeridionalCut in
open scoped Simplicial in
/-- Changing the exterior chart and evaluating a marked horizontal disk
on a homogeneous coefficient compute the actual signed cylinder in the
new chart. This formula holds on noncycles in every simplex degree
(F 354–368, X 6503–6507, 8121–8123). -/
theorem chart_coefficient {W W' : TopCat.{0}} (u : W ⟶ W') {n : ℕ} {h q : ℤ}
    (s : (TopCat.toSSet.obj W) _⦋n⦌) (v : d.split.deg h q) :
    (((placeFoamChains u d.action q).f n).f h).hom (foamSimplex s v) =
      foamSimplex ((TopCat.toSSet.map u).app _ s)
        ⟨d.action.f v.val, d.action.deg_le h q v.property⟩ :=
  placeFoamChains_apply u d.action s v

open CategoryTheory Annular.MeridionalCut in
open scoped Simplicial in
/-- Changing aperture charts on a marked horizontal cut places the actual
normalized signed disk operator on each exterior simplex, also on
nonclosed foam coefficients. Its output keeps the movie's quantum shift
(F 354–368, 578–586; X 6503–6507, 8121–8123). -/
theorem chart_simplex {P W : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [TopologicalSpace W] [T2Space W] (T : ThomModel) (E E' : MovingCover P W)
    (q : ℤ) {n : ℕ} (s : (patchFamilies T E.track) _⦋n⦌) :
    (patchFamilies T E.track).ιChainComplex s ≫ (E.chartAction T E' d.action q).f n =
      d.action.quantumCochains q ≫
        (patchFamilies T E'.track).ιChainComplex ((E.chartIso T E').hom.app _ s) :=
  E.chartAction_simplex T E' d.action q s

open CategoryTheory Annular.MeridionalCut in
open scoped Simplicial in
/-- Recutting through an intermediate moving chart gives the same
normalized coefficient in the final aperture as the direct recut
(F 354–368, X 6503–6507, 8121–8123). -/
theorem chart_through {P W : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [TopologicalSpace W] [T2Space W] (T : ThomModel) (E F J : MovingCover P W)
    (q : ℤ) {n : ℕ} (s : (patchFamilies T E.track) _⦋n⦌) :
    (patchFamilies T E.track).ιChainComplex s ≫ (E.chartAction T J d.action q).f n =
      d.action.quantumCochains q ≫ (patchFamilies T J.track).ιChainComplex
        ((F.chartIso T J).hom.app _ ((E.chartIso T F).hom.app _ s)) := by
  rw [d.chart_simplex]
  have h : (E.chartIso T F).hom ≫ (F.chartIso T J).hom = (E.chartIso T J).hom := by
    simp [MovingCover.chartIso]
  rw [← h]
  rfl

/-- Value using the actual signed action of the cylinder of the disk
exterior on a cocycle in the split input (F 1272–1302, X 8121–8123). -/
def signed :=
  let x := (GComplex.exists_cls d.state).choose
  let hx := (GComplex.exists_cls d.state).choose_spec.choose
  d.exterior ((G.marking.evaluator.signed.linkComplex d.link).cls
    (d.action.f x) (d.action.map_closed hx))

/-- The signed and ordinary values agree in the open exterior. In particular
there is no independent movie sign to choose for a handle or cable end
once its marked horizontal cut has been supplied (X 6498–6519). -/
theorem signed_eq_ordinary : d.signed = d.ordinary :=
  congrArg d.exterior (G.marking.exteriorAction_agrees d.ball _ _
    (GComplex.exists_cls d.state).choose_spec.choose_spec)

/-- Linearity extends the disk comparison to a finite expansion into
marked length-zero terms (X 6499–6502). -/
theorem sum_signed (ds : List (DiskCut G V)) :
    (ds.map signed).sum = (ds.map ordinary).sum :=
  congrArg (fun f => (ds.map f).sum) (funext signed_eq_ordinary)

end DiskCut

variable [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonData S}

/-- The unlocalized endomorphisms of the empty object on Y (X 8097–8099, 8121). -/
abbrev FaceEnd (S : VacuumSewing G K pin) :=
  (S.eval.face.C.Hom S.eval.face.vacObj S.eval.face.vacObj).H

/-- Cuts at the eight cores and eleven slots. These belong to the local
algebras, prior to pushing a class into either module (X 6498–6507,
6516–6523, 8096–8106). -/
structure SheetCuts (M : PolygonData S) where
  /-- Object on each core at which the horizontal cut gives an endomorphism. -/
  corePt : ∀ i, (S.seamAlg i).Obj
  corePt_eq : ∀ i, (S.seamToR i).obj (corePt i) = S.pt
  finalPt_eq : M.vacuumToFinal.obj S.pt = M.ptf
  /-- Labelled disk expansion of each oriented core sheet (X 8098–8106). -/
  cores : ∀ i, List (DiskCut G (((S.seamAlg i).Hom (corePt i) (corePt i)).H × FaceEnd S))
  /-- Labelled disk expansion of each paired slot sheet (X 8106–8113). -/
  slots : ∀ e, List (DiskCut G
    (((S.slotAlg e).Hom (M.slotVacuum e) (M.slotVacuum e)).H × FaceEnd S))

/-- Read the same cuts by signed cylinder actions or by ordinary
evaluation of the horizontally cut balls (X 6503–6506, 8121–8123). -/
def SheetCuts.sheets (c : SheetCuts M) (movie : Bool) : Sheets M where
  corePt := c.corePt
  corePt_eq := c.corePt_eq
  finalPt_eq := c.finalPt_eq
  coreClass i := ((c.cores i).map (if movie then DiskCut.signed else DiskCut.ordinary)).sum.1
  slotClass e := ((c.slots e).map (if movie then DiskCut.signed else DiskCut.ordinary)).sum.1

/-- Equality in the seam and slot algebras themselves, so it applies to
both actions and to the cap slide (X 6498–6523, 8121–8123). -/
theorem SheetCuts.signed_eq (c : SheetCuts M) : c.sheets true = c.sheets false := by
  simp only [SheetCuts.sheets, Bool.false_eq_true, ↓reduceIte, DiskCut.sum_signed]

/-- The missing F:1.1 pasting with an arbitrary cap coefficient in the hole.
The two endpoint laws mark separate local operations. Constancy along the
specific slide is proved from its path on the positive bank (X 8169–8172). -/
structure CapPasting {s : Sheets M} (c : CapSlide.Collar03 K) where
  /-- Fill a framed positive tube by the standard lifted opposite pair. -/
  paste : CapSlide.SmoothComponent K.cutY →
    S.polygonCap.C.H →ₗ[k] (S.N.obj S.pt).H
  cap : ∀ x, S.capToN.mapH (S.polygonCap.pair.mapH x) =
    paste (Quot.mk _ (CapSlide.positive K.cutY (K.cap 0) (fun _ => K.cap_pos 0 _))) x
  slot : ∀ x, paste (Quot.mk _ (CapSlide.positive K.cutY c.slot c.slot_pos)) x =
    (S.N.act S.pt S.pt).mapH₂ (S.capToN.mapH x) (s.sourceSlot 0)

/-- The source operator identity from the framed slide, with the same
coefficient throughout and before the final localization (X 8169–8172). -/
theorem CapPasting.move {s : Sheets M} {c : CapSlide.Collar03 K} (C : CapPasting (s := s) c) :
    CapSlotMove s := fun x => (C.cap x).trans
  ((congrArg (fun a => C.paste a x) (CapSlide.component_toSlot c)).trans (C.slot x))

/-- The unlocalized page value, on the actual empty filling of the negative
bank of the original cut (X 8116–8123). -/
def onEmpty (a : FaceEnd S) :=
  (S.eval.capNeg.act S.eval.face.vacObj S.eval.face.vacObj).mapH₂ a
    ((S.eval.capNeg.obj S.eval.face.vacObj).cls S.eval.emptyNeg S.eval.emptyNeg_closed)

omit [CharZero k] in
private theorem move_left {C D : DGCat k} (F : DGFunctor C D) {L : C.LeftModule} {L' : D.LeftModule}
    (w : L.Hom (F.restrictLeft L')) {a : C.Obj} {b : D.Obj} (h : F.obj a = b)
    (e : (C.Hom a a).H) (x : (L.obj a).H) :
    atPoint (fun d => (L'.obj d).H) h ((w.app a).mapH ((L.act a a).mapH₂ e x)) =
      (L'.act b b).mapH₂ (atPoint (fun d => (D.Hom d d).H) h ((F.map a a).mapH e))
        (atPoint (fun d => (L'.obj d).H) h ((w.app a).mapH x)) := by
  cases h
  exact GComplex.Hom.mapH₂_natural _ _ (F.map a a) (w.app a) (w.app a)
    (fun f m => w.app_actL a a f m) e x

/-- Mark the two unnormalized stacks by their signed sheets and lifts
at the **original** page. The dg change of base compares endomorphisms and
the empty cycle separately, prior to applying any action (X 8096–8127). -/
structure PageCylinderCut (s : Sheets M) where
  /-- Numerator (true) and negative-collar denominator (false) on the unlocalized face. -/
  raw : Bool → FaceEnd S
  /-- Evaluation of a framed lifted component after attachment to O. -/
  attach : (Fin 11 → ℤ × ℤ) → ZerothHomotopy (Circle × Displacement K.cutY) →
    (S.eval.capNeg.obj S.eval.face.vacObj).H
  numerator : onEmpty (raw true) = attach (banks cores) (.mk (1, liftReading K.cutY cores))
  denominator : onEmpty (raw false) =
    attach (banks negCollars) (.mk (-1, liftReading K.cutY negCollars))
  /-- Pointed dg comparison for the raw cylinders, through the localizations. -/
  base : DGFunctor S.eval.face.C M.Rf
  point : base.obj S.eval.face.vacObj = M.ptf
  /-- Left-module map from the original page through the marked base change. -/
  pageMap : S.eval.capNeg.Hom (base.restrictLeft M.Kf)
  empty : atPoint (fun b => (M.Kf.obj b).H) point ((pageMap.app _).mapH
    ((S.eval.capNeg.obj _).cls S.eval.emptyNeg S.eval.emptyNeg_closed)) = vacuum M
  cylinders : ∀ b, atPoint (fun a => (M.Rf.Hom a a).H) point ((base.map _ _).mapH (raw b)) =
    if b then s.num else s.den

namespace PageCylinderCut

variable {s : Sheets M} (c : PageCylinderCut s)

/-- The two fixed actions already agree before inverting a slot or a jet.
This is the equality needed to clear denominators (X 8121–8125). -/
theorem raw_eq : onEmpty (c.raw true) = onEmpty (c.raw false) :=
  c.numerator.trans ((congrArg₂ c.attach (funext fun e =>
    (boundary_and_level e).1.trans (boundary_and_level e).2.1.symm)
    (framed_level K.cutY)).trans c.denominator.symm)

/-- Push an original page value to the marked final object. -/
def push (x : (S.eval.capNeg.obj S.eval.face.vacObj).H) :=
  atPoint (fun b => (M.Kf.obj b).H) c.point ((c.pageMap.app _).mapH x)

/-- The pointed dg comparison preserves action of each raw cylinder on the vacuum. -/
theorem raw_map (b : Bool) :
    c.push (onEmpty (c.raw b)) = leftAct (M := M) (if b then s.num else s.den) (vacuum M) :=
  (move_left c.base c.pageMap c.point (c.raw b) _).trans
    ((congrArg₂ (fun e x => (M.Kf.act M.ptf M.ptf).mapH₂ e x) (c.cylinders b) c.empty).trans
      ((M.Kf.act M.ptf M.ptf).cohomologyTensor_tmul _ _).symm)

/-- Construct the localized page placement from unlocalized cylinder
comparisons. Naturality supplies both action equations on the final module
(X 8121–8127). -/
def placement (p : PolygonPlacement s) : Placement s where
  toPolygonPlacement := p
  page b x := c.push (c.attach b x)
  num_page := (c.raw_map true).symm.trans (congrArg c.push c.numerator)
  den_page := (c.raw_map false).symm.trans (congrArg c.push c.denominator)

end PageCylinderCut

/-- Stack endomorphisms in a single unlocalized face, including its actual
identity in the empty word (X 8097–8113). -/
def stackAt {R : Type} [CommRing R] (C : DGCat R) (p : C.Obj) (word : List (C.Hom p p).H) :=
  word.foldr (fun x y => C.cohomologyCategory.compL p p p x y) (C.cohomologyCategory.id p)

/-- Image of an endomorphism under a pointed functor. -/
def endMap {C D : DGCat k} (F : DGFunctor C D) {a : C.Obj} {b : D.Obj}
    (h : F.obj a = b) (x : (C.Hom a a).H) :=
  atPoint (fun z => (D.Hom z z).H) h ((F.map a a).mapH x)

omit [CharZero k] in
theorem endMap_mul {C D : DGCat k} (F : DGFunctor C D) {a : C.Obj} {b : D.Obj}
    (h : F.obj a = b) (x y : (C.Hom a a).H) :
    endMap F h (C.cohomologyCategory.compL a a a x y) =
      D.cohomologyCategory.compL b b b (endMap F h x) (endMap F h y) := by
  cases h
  exact GComplex.Hom.mapH₂_natural _ _ (F.map _ _) (F.map _ _) (F.map _ _)
    (fun g f => F.map_comp a a a f g) x y

omit [CharZero k] in
theorem endMap_id {C D : DGCat k} (F : DGFunctor C D) {a : C.Obj} {b : D.Obj}
    (h : F.obj a = b) : endMap F h (C.cohomologyCategory.id a) = D.cohomologyCategory.id b := by
  cases h
  exact GComplex.cls_congr _ _ _ (F.map_id a)

omit [CharZero k] in
private theorem endMap_stack {C D : DGCat k} (F : DGFunctor C D) {a : C.Obj} {b : D.Obj}
    (h : F.obj a = b) (word : List (C.Hom a a).H) :
    endMap F h (stackAt C a word) = stackAt D b (word.map (endMap F h)) :=
  match word with
  | [] => endMap_id F h
  | x :: xs => (endMap_mul F h x _).trans (congrArg
      (D.cohomologyCategory.compL b b b (endMap F h x)) (endMap_stack F h xs))

/-- Group the six handle sheets in bar order, composing the two cable
ends in their marked order (X 6506–6519, 8097–8113). -/
def sheetBlocks {R : Type} [CommRing R] (C : DGCat R) (p : C.Obj)
    (core : Fin 8 → (C.Hom p p).H) : Fin 7 → (C.Hom p p).H :=
  ![core 0, core 3, core 1, core 2, core 4, core 5,
    C.cohomologyCategory.compL p p p (core 6) (core 7)]

/-- The two unnormalized stacks at a specified object, also over the
integral ring (X 8097–8113, 8121–8123). -/
def sheetWord {R : Type} [CommRing R] (C : DGCat R) (p : C.Obj)
    (core : Fin 8 → (C.Hom p p).H) (slot : Fin 11 → (C.Hom p p).H) (b : Bool) :=
  stackAt C p (if b then List.ofFn (sheetBlocks C p core) else List.ofFn slot)

/-- A change of coefficient rings which preserves the marked identity and
composition takes the two words to the words in the new face. It suffices
to compare individual sheets (X 8097–8113, 8121–8125). -/
theorem map_sheetWord {R T : Type} [CommRing R] [CommRing T] {C : DGCat R} {D : DGCat T}
    {p : C.Obj} {q : D.Obj} (f : (C.Hom p p).H → (D.Hom q q).H)
    (id_eq : f (C.cohomologyCategory.id p) = D.cohomologyCategory.id q)
    (comp_eq : ∀ x y, f (C.cohomologyCategory.compL p p p x y) =
      D.cohomologyCategory.compL q q q (f x) (f y))
    (cores : Fin 8 → (C.Hom p p).H) (slots : Fin 11 → (C.Hom p p).H)
    (cores' : Fin 8 → (D.Hom q q).H) (slots' : Fin 11 → (D.Hom q q).H)
    (hc : ∀ i, f (cores i) = cores' i) (hs : ∀ e, f (slots e) = slots' e) (b : Bool) :
    f (sheetWord C p cores slots b) = sheetWord D q cores' slots' b := by
  have stack_eq (l : List (C.Hom p p).H) :
      f (stackAt C p l) = stackAt D q (l.map f) :=
    List.recOn l id_eq (fun x xs ih => (comp_eq x _).trans (congrArg
      (D.cohomologyCategory.compL q q q (f x)) ih))
  have hb (i : Fin 7) : f (sheetBlocks C p cores i) = sheetBlocks D q cores' i := by
    fin_cases i <;> first
      | exact hc _
      | exact (comp_eq _ _).trans
          (congrArg₂ (fun x y => D.cohomologyCategory.compL q q q x y) (hc 6) (hc 7))
  cases b <;> exact (stack_eq _).trans (congrArg (stackAt D q) ((List.map_ofFn ..).trans
    (congrArg List.ofFn (funext (by first | exact hs | exact hb)))))

namespace SheetCuts

variable (c : SheetCuts M)

/-- The same signed disk contractions, read in the original face. -/
def faceCore (i : Fin 8) : FaceEnd S := ((c.cores i).map DiskCut.signed).sum.2

/-- Opposite slot pair, read in the original face. -/
def faceSlot (e : Fin 11) : FaceEnd S := ((c.slots e).map DiskCut.signed).sum.2

/-- The six handle faces and the actual composite of the opposite cable
ends before localization (X 6506–6519, 8096–8113). -/
def faceBlock : Fin 7 → FaceEnd S :=
  sheetBlocks S.eval.face.C S.eval.face.vacObj c.faceCore

/-- Two fixed cylinder endomorphisms obtained by composing the disk cuts
in the **original** face algebra (X 8121–8123). -/
def faceStack (numerator : Bool) : FaceEnd S :=
  sheetWord S.eval.face.C S.eval.face.vacObj c.faceCore c.faceSlot numerator

end SheetCuts

/-- Local base change of each individual sheet, together with its page
attachment before localization. The two stacked endomorphisms and their
images under the dg functor are computed (X 8096–8127). -/
structure HorizontalPage (c : SheetCuts M) where
  /-- Attach a framed stack with its prescribed signed banks and lift to the original page. -/
  attach : (Fin 11 → ℤ × ℤ) → ZerothHomotopy (Circle × Displacement K.cutY) →
    (S.eval.capNeg.obj S.eval.face.vacObj).H
  numerator : onEmpty (c.faceStack true) = attach (banks cores) (.mk (1, liftReading K.cutY cores))
  denominator : onEmpty (c.faceStack false) =
    attach (banks negCollars) (.mk (-1, liftReading K.cutY negCollars))
  /-- Change of coefficients from the original face to the final localized face. -/
  base : DGFunctor S.eval.face.C M.Rf
  point : base.obj S.eval.face.vacObj = M.ptf
  /-- Left-module map from the original page through the marked base change. -/
  pageMap : S.eval.capNeg.Hom (base.restrictLeft M.Kf)
  empty : atPoint (fun b => (M.Kf.obj b).H) point ((pageMap.app _).mapH
    ((S.eval.capNeg.obj _).cls S.eval.emptyNeg S.eval.emptyNeg_closed)) = vacuum M
  core : ∀ i, endMap base point (c.faceCore i) = (c.sheets true).core i
  slot : ∀ e, endMap base point (c.faceSlot e) = (c.sheets true).slot e

namespace HorizontalPage

variable {c : SheetCuts M} (p : HorizontalPage c)

private theorem blocks (i : Fin 7) :
    endMap p.base p.point (c.faceBlock i) = (c.sheets true).block i := by
  fin_cases i <;> first
    | exact p.core _
    | exact (endMap_mul p.base p.point _ _).trans
        (congrArg₂ (fun x y => mulAt (M := M) x y) (p.core 6) (p.core 7))

/-- Base change of both stacks follows from the local comparisons for the
same signed disk cuts and functoriality of composition (X 8121–8127). -/
theorem map_stacks (b : Bool) : endMap p.base p.point (c.faceStack b) =
    if b then (c.sheets true).num else (c.sheets true).den := by
  cases b
  · exact (endMap_stack p.base p.point (List.ofFn c.faceSlot)).trans
      (congrArg (stackAt M.Rf M.ptf)
        ((List.map_ofFn ..).trans (congrArg List.ofFn (funext p.slot))))
  · exact (endMap_stack p.base p.point (List.ofFn c.faceBlock)).trans
      (congrArg (stackAt M.Rf M.ptf)
        ((List.map_ofFn ..).trans (congrArg List.ofFn (funext p.blocks))))

/-- Construct the page comparison from individual sheets and the two
framed attachments before localization (X 8096–8127). -/
def cut : PageCylinderCut (c.sheets true) where
  raw := c.faceStack
  attach := p.attach
  numerator := p.numerator
  denominator := p.denominator
  base := p.base
  point := p.point
  pageMap := p.pageMap
  empty := p.empty
  cylinders := p.map_stacks

end HorizontalPage
end ExoticS4.SeamVolume
