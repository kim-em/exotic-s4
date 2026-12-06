module

public import ExoticS4.Lib.Gl2.Tangle.CxCone
import all ExoticS4.Lib.Gl2.Tangle.CxCone
public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import ExoticS4.Lib.Gl2.Tangle.Diagram
public import ExoticS4.Lib.Gl2.Tangle.Local
public import ExoticS4.Lib.Gl2.Tangle.CxExpand

/-!
# Finite foam resolutions by cones

A finite signed resolution complex is obtained from its actual shifted webs by
attaching one summand at a time (X 1748–1751, 3931–3933; F 3944–3948).
-/

public noncomputable section

namespace ExoticS4.Gl2.Tangle.Cx

open CategoryTheory CategoryTheory.Limits
open private sumFst sumSnd sumInl sumInr coneD sumMat from ExoticS4.Lib.Gl2.Tangle.CxCone

variable {A : Type*} [Category.{0} A] [Preadditive A] {X Y : Cx A}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The four entries of the cone differential in source-first order (F 2596–2601). -/
private theorem cone_d_block (f : X ⟶ Y) (i j : X.X.ι ⊕ Y.X.ι) :
    (cone f).d i j = match i, j with
      | .inl a, .inl b => (X.hShift 1).d a b
      | .inl a, .inr b => f.f a b
      | .inr _, .inl _ => 0
      | .inr a, .inr b => Y.d a b := by
  classical
  cases i <;> cases j <;> simp [cone, coneD, sumFst, sumSnd, sumInl, sumInr,
    Mat_.comp_apply, Mat_.id_apply, sumMat, dite_comp, comp_dite,
    -Preadditive.neg_comp, -Preadditive.comp_neg]

variable (K : Cx A) (v : K.X.ι)

private theorem missing_column (low : ∀ i, K.deg v ≤ K.deg i) (i : K.X.ι) : K.d i v = 0 :=
  not_ne_iff.mp fun hn => (not_lt_of_ge (low i)) (by linarith [K.d_deg i v hn])

open Classical in
private theorem tail_square (low : ∀ i, K.deg v ≤ K.deg i) (i j : K.X.ι) :
    ∑ t : {t : K.X.ι // t ≠ v}, K.d i t ≫ K.d t j = 0 := by
  simpa only [Mat_.comp_apply, Fintype.sum_eq_add_sum_subtype_ne _ v,
    missing_column K v low, zero_comp, zero_add] using
    (show (K.d ≫ K.d) i j = 0 from congrArg (fun f : K.X ⟶ K.X => f i j) K.d_comp_d)

open Classical in
private def tailComplex (low : ∀ i, K.deg v ≤ K.deg i) : Cx A where
  X := ⟨{t : K.X.ι // t ≠ v}, fun t => K.X.X t⟩
  deg t := K.deg t
  d i j := K.d i j
  d_deg i j := K.d_deg i j
  d_comp_d := Mat_.hom_ext _ _ fun i j => tail_square K v low i j

private def attachCell (low : ∀ i, K.deg v ≤ K.deg i) :
    single (K.X.X v) (K.deg v + 1) ⟶ tailComplex K v low where
  f _ j := K.d v j.val
  deg _ j h := (K.d_deg v j.val h).trans (add_zero _).symm
  comm := by
    apply Mat_.hom_ext _ _ fun i j => ?_
    rw [show (single (K.X.X v) (K.deg v + 1)).d = 0 from rfl, zero_comp]
    exact (tail_square K v low v j.val).symm

open Classical in
private def insertIndex {I : Type} (v : I) : Unit ⊕ {t : I // t ≠ v} ≃ I :=
  (Equiv.sumComm ..).trans ((Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe v))

private def attachIso (low : ∀ i, K.deg v ≤ K.deg i) : cone (attachCell K v low) ≅ K :=
  coordinateIso _ K (insertIndex v)
    (fun i => match i with
      | .inl _ => Iso.refl _
      | .inr _ => Iso.refl _)
    (fun i => by cases i <;> simp [cone, hShift, single, tailComplex] <;> rfl)
    (fun i j => by
      cases i <;> cases j <;> rw [cone_d_block] <;>
        simp only [single, tailComplex, ne_eq, attachCell, Int.negOnePow_one, Units.val_neg,
          Units.val_one, Int.reduceNeg, smul_zero, Iso.refl_hom, Category.comp_id,
          Category.id_comp] <;> first | rfl | exact (missing_column K v low _).symm)

/-- Finite cones of homologically shifted single webs. The cone uses the
actual chain map and the isomorphisms are chain isomorphisms. -/
inductive FiniteWebCones (S : A → Prop) : Cx A → Prop where
  | empty (K : Cx A) (h : IsEmpty K.X.ι) : FiniteWebCones S K
  | cell (W : A) (n : ℤ) (h : S W) : FiniteWebCones S (single W n)
  | iso {K L : Cx A} (e : K ≅ L) : FiniteWebCones S K → FiniteWebCones S L
  | cone {K L : Cx A} (f : K ⟶ L) :
      FiniteWebCones S K → FiniteWebCones S L → FiniteWebCones S (Cx.cone f)

/-- Peel a minimum-degree summand. Its outgoing differential is the attaching map.
This applies to every crossing in a presented diagram with the original cube signs
(X 1748–1750, F 3944–3945). -/
theorem finiteWebCones_of_terms (S : A → Prop) (K : Cx A)
    (cells : ∀ i n, FiniteWebCones S (single (K.X.X i) n)) : FiniteWebCones S K := by
  classical
  match isEmpty_or_nonempty K.X.ι with
  | .inl h => exact .empty K h
  | .inr h =>
    obtain ⟨v, low⟩ := Finite.exists_min K.deg
    exact .iso (attachIso K v low) (.cone (attachCell K v low) (cells v _)
      (finiteWebCones_of_terms S (tailComplex K v low) (fun j n => cells j.val n)))
termination_by Fintype.card K.X.ι
decreasing_by classical exact Fintype.card_subtype_lt (x := v) (not_not_intro rfl)

end ExoticS4.Gl2.Tangle.Cx

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory
variable {R k B : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} (S : FoamCat P k B → Prop)

/-- Present a crossing-free vertex by stripping *specified bare circles* and
retaining both quantum shifts at each neck cut (F 1211–1212, 1233–1247).
The terminal predicate can retain the signed parallel cores at the meridian. -/
inductive CircleRemoval : FoamCat P k B → Prop where
  | stop (W) (h : S W) : CircleRemoval W
  | circle (W : FoamCat P k B) : CircleRemoval (W.shiftBy 1) → CircleRemoval (W.shiftBy (-1)) →
      CircleRemoval W.circleObject

/-- Each bare circle splits by the actual cap, cup and dot matrices, at any
homological degree. Iterating places the vertex in the finite cone closure. -/
theorem CircleRemoval.single_mem {W : FoamCat P k B} (h : CircleRemoval S W) (n : ℤ) :
    Cx.FiniteWebCones S (Cx.single W n) := by
  induction h generalizing n with
  | stop W h => exact .cell W n h
  | circle W _ _ plus minus =>
    let e := Cx.expandIso (Cx.single W.circleObject n) (fun _ => W.circlePair)
      (fun _ => W.delooping)
    exact .iso e.symm (Cx.finiteWebCones_of_terms S _ (fun ⟨_, b⟩ m =>
      match b with | false => plus m | true => minus m))

/-- A signed crossing diagram is generated by the terminal webs of its
circle removals. This uses the differential of `D.complex`, including for
tensor, reglue and close (X 3931–3933; F 3944–3948). -/
theorem diagram_mem_finiteWebCones (D : Diagram P k B)
    (cut : ∀ i, CircleRemoval S (D.complex.X.X i)) : Cx.FiniteWebCones S D.complex :=
  Cx.finiteWebCones_of_terms S D.complex fun i => (cut i).single_mem S

end ExoticS4.Gl2.Tangle.FoamCat
