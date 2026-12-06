module

public import ExoticS4.Lib.Homological.DGCat.BarStringCohomology
public import ExoticS4.Lib.Homological.DGCat.BarLengthPage

/-! # From primitives on strings to primitives on a whole internal layer

F 2748–2756. Over a field a cycle in the internal direct sum of tensor
complexes can have a primitive even if none of its chosen chain summands
is a tensor of cycles. Test the end difference on pure closed strings
using the actual bar Künneth equivalence.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [Field k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- A suspended arrow and a closed tail give a closed bar generator. -/
def closedBarGen (W : C.Obj → GComplex k) (c d : C.Obj)
    (v : (C.Hom d c).cocycles) (t : (W d).cocycles) : (C.barStep W c).cocycles :=
  ⟨barGen C W c d v.val t.val, by
    change (C.barStep W c).d _ = 0
    simp only [barStep_d_gen, show (C.Hom d c).d v.val = 0 from v.property,
      show (W d).d t.val = 0 from t.property, map_zero, LinearMap.zero_apply, neg_zero, sub_zero]⟩

/-- A pure closed tail in the original internal bar, before taking classes
(F 2748–2754). -/
def closedStringTail : ∀ {n : ℕ} (a : Fin (n + 1) → C.Obj)
    (_ : ∀ i : Fin n, (C.Hom (a i.succ) (a i.castSucc)).cocycles)
    (_ : (L.obj (a (Fin.last n))).cocycles), (barT L n (a 0)).cocycles
  | 0, _, _, z => z
  | n + 1, a, x, z =>
    closedBarGen (barT L n) (a 0) (a 1) (x 0) (closedStringTail (Fin.tail a) (Fin.tail x) z)

private theorem closedStringTail_class : ∀ {n : ℕ} (a : Fin (n + 1) → C.Obj)
    (x : ∀ i : Fin n, (C.Hom (a i.succ) (a i.castSucc)).cocycles)
    (z : (L.obj (a (Fin.last n))).cocycles),
    (barTCohomology L n (a 0)).symm
      ((barT L n (a 0)).cls (closedStringTail L a x z).val (closedStringTail L a x z).property) =
      stringTail L a (fun i => (C.Hom _ _).cls (x i).val (x i).property)
        ((L.obj _).cls z.val z.property)
  | 0, _, _, _ => rfl
  | n + 1, a, x, z => by
    apply (barTCohomology L (n + 1) (a 0)).symm_apply_eq.mpr
    let tail := closedStringTail L (Fin.tail a) (Fin.tail x) z
    exact ((barTCohomology_gen L n (a 0) (a 1) (x 0).val (x 0).property
      tail.val tail.property).symm.trans (congrArg
        (fun v => barTCohomology L (n + 1) (a 0)
          (barGen C.cohomologyCategory _ _ _ ((C.Hom _ _).cls (x 0).val (x 0).property) v))
        (closedStringTail_class (Fin.tail a) (Fin.tail x) z)))

/-- A primitive for the end difference on each tensor of closed inputs is
enough for all internal cycles, in every Laurent degree. The hypothesis
can use the sum of the signed slot primitives (F 2748–2756). -/
theorem barLayer_primitive_of_closed_strings (n : ℕ) (f : Module.End k (barLayer M L n).V)
    (comm : ∀ z, f ((barLayer M L n).d z) = (barLayer M L n).d (f z))
    (pure : ∀ (a : Fin (n + 1) → C.Obj) (m : (M.obj (a 0)).cocycles)
      (x : ∀ i : Fin n, (C.Hom (a i.succ) (a i.castSucc)).cocycles)
      (z : (L.obj (a (Fin.last n))).cocycles), ∃ h, (barLayer M L n).d h =
        f (layerGen M (barT L n) (a 0) m.val (closedStringTail L a x z).val))
    (v : (barLayer M L n).V) (hv : (barLayer M L n).d v = 0) :
    ∃ h, (barLayer M L n).d h = f v := by
  let e := barLayerCohomology M L n
  let F := mapTotalH f comm
  have vanish : F.comp e.toLinearMap = 0 := by
    apply layerW_ext
    intro c m t
    let ins := layerGen M.cohomology (barT L.cohomology n) c m
    suffices eq : (F.comp e.toLinearMap).comp ins = 0 from LinearMap.congr_fun eq t
    apply stringTail_ext
    intro b x z
    let a : Fin (n + 1) → C.Obj := Fin.cons c b
    obtain ⟨m', hm, rfl⟩ := exists_cls m
    obtain ⟨z', hz, rfl⟩ := exists_cls z
    choose y dy hy using fun i => exists_cls (x i)
    let ys (i : Fin n) : (C.Hom (a i.succ) (a i.castSucc)).cocycles := ⟨y i, dy i⟩
    let tail := closedStringTail L a ys ⟨z', hz⟩
    have ex : (barTCohomology L n c).symm ((barT L n c).cls tail.val tail.property) =
        stringTail L a x ((L.obj _).cls z' hz) :=
      (closedStringTail_class L a ys ⟨z', hz⟩).trans
        (congrArg (fun u => stringTail L a u ((L.obj _).cls z' hz)) (funext hy))
    have cls := barLayerCohomology_gen M L n c m' hm tail.val tail.property
    rw [ex] at cls
    exact (congrArg F cls).trans (((barLayer M L n).cls_eq_zero_iff_exists _ _).mpr
      (pure a ⟨m', hm⟩ ys ⟨z', hz⟩))
  apply ((barLayer M L n).cls_eq_zero_iff_exists _ (map_closed_of_comm f comm hv)).mp
  exact (congrArg F (e.apply_symm_apply ((barLayer M L n).cls v hv))).symm.trans
    (LinearMap.congr_fun vanish _)

end ExoticS4.DGCat
