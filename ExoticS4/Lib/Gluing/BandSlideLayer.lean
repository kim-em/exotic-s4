module

public import ExoticS4.Lib.Homological.DGCat.BarStringCohomology
public import ExoticS4.Lib.Gluing.PageEndSlide
public import Mathlib.LinearAlgebra.Eigenspace.Basic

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

private theorem barLayer_test_closed_strings (n : ℕ) {U : Type} [AddCommGroup U] [Module k U]
    (F : (barLayer M L n).H →ₗ[k] U)
    (pure : ∀ (a : Fin (n + 1) → C.Obj) (m : (M.obj (a 0)).cocycles)
      (x : ∀ i : Fin n, (C.Hom (a i.succ) (a i.castSucc)).cocycles)
      (z : (L.obj (a (Fin.last n))).cocycles) h,
      F ((barLayer M L n).cls
        (layerGen M (barT L n) (a 0) m.val (closedStringTail L a x z).val) h) = 0)
    (ξ : (barLayer M L n).H) : F ξ = 0 := by
  let e := barLayerCohomology M L n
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
    exact (congrArg F cls).trans (pure a ⟨m', hm⟩ ys ⟨z', hz⟩ _)
  exact (congrArg F (e.apply_symm_apply ξ)).symm.trans (LinearMap.congr_fun vanish _)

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
  apply ((barLayer M L n).cls_eq_zero_iff_exists _ (map_closed_of_comm f comm hv)).mp
  exact barLayer_test_closed_strings M L n (mapTotalH f comm) (fun a m x z h =>
    ((barLayer M L n).cls_eq_zero_iff_exists _ (map_closed_of_comm f comm h)).mpr
      (pure a m x z)) ((barLayer M L n).cls v hv)

private theorem class_pow {A : GComplex k} (f : Module.End k A.V)
    (comm : ∀ x, f (A.d x) = A.d (f x)) (j : ℕ) (x : A.V) (hx : A.d x = 0) :
    ∃ h, (mapTotalH f comm ^ j) (A.cls x hx) = A.cls ((f ^ j) x) h := by
  induction j with
  | zero => exact ⟨hx, rfl⟩
  | succ j ih =>
    obtain ⟨h, eq⟩ := ih
    simp only [pow_succ', mul_apply_eq_comp]
    exact ⟨map_closed_of_comm f comm h, congrArg (mapTotalH f comm) eq⟩

/-- Each pure closed string has a power of the indicated layer endomorphism
that bounds. Both exponent and primitive may depend on the string (F 2772–2785). -/
def ClosedStringPowerBounds (n : ℕ) (f : Module.End k (barLayer M L n).V) : Prop :=
  ∀ (a : Fin (n + 1) → C.Obj) (m : (M.obj (a 0)).cocycles)
      (x : ∀ i : Fin n, (C.Hom (a i.succ) (a i.castSucc)).cocycles)
      (z : (L.obj (a (Fin.last n))).cocycles), ∃ j : ℕ, ∃ h, (barLayer M L n).d h =
        (f ^ j) (layerGen M (barT L n) (a 0) m.val (closedStringTail L a x z).val)

/-- After filling a closed page, the exponent on a pure closed string may depend on
every factor. The generalized zero eigenspace is a submodule, so the powers
give actual primitives on all internal cycles (F 2770–2786). -/
theorem barLayer_primitive_of_closed_string_powers (n : ℕ) (f : Module.End k (barLayer M L n).V)
    (comm : ∀ z, f ((barLayer M L n).d z) = (barLayer M L n).d (f z))
    (pure : ClosedStringPowerBounds M L n f)
    (v : (barLayer M L n).V) (hv : (barLayer M L n).d v = 0) :
    ∃ j : ℕ, ∃ h, (barLayer M L n).d h = (f ^ j) v := by
  let F : Module.End k (barLayer M L n).H := mapTotalH f comm
  let N := F.maxGenEigenspace 0
  have mem (ξ : (barLayer M L n).H) : ξ ∈ N ↔ ∃ j : ℕ, (F ^ j) ξ = 0 := by
    simp only [N, Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
  have van := barLayer_test_closed_strings M L n N.mkQ (fun a m x z h => by
    obtain ⟨j, p, hp⟩ := pure a m x z
    obtain ⟨dh, eq⟩ := class_pow f comm j _ h
    exact (Submodule.Quotient.mk_eq_zero N).mpr ((mem _).mpr ⟨j, eq.trans
      (((barLayer M L n).cls_eq_zero_iff_exists _ dh).mpr ⟨p, hp⟩)⟩)) ((barLayer M L n).cls v hv)
  obtain ⟨j, hj⟩ := (mem _).mp ((Submodule.Quotient.mk_eq_zero N).mp van)
  obtain ⟨dh, eq⟩ := class_pow f comm j _ hv
  exact ⟨j, ((barLayer M L n).cls_eq_zero_iff_exists _ dh).mp (eq.symm.trans hj)⟩

end ExoticS4.DGCat

namespace ExoticS4.MarkedExcision.PageReading

open DGCat GComplex
open scoped TensorProduct

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {F : FaceTheory k o cut T}
  {S : cut.Seam} {C : S.ProductCollar} {E : MarkedExcision F C}
  {s t : F.Link} (a : PageReading E s) (b : PageReading E t)

local notation "D" => E.bands.relTensor E.negative E.positive
local notation "M" =>
  E.negative.homModule (E.negObj a.profile a.negative) (E.negObj b.profile b.negative)
local notation "L" =>
  E.positive.homModule (E.posObj a.profile a.positive) (E.posObj b.profile b.positive)

/-- On the actual marked face Hom, filling the omitted disk only requires a
possibly different power for each pure closed string, once the geometric
end insertions have been identified (F 2748–2756, 2770–2786). -/
theorem faceEnd_of_closed_string_powers (u : (a.hom a).cocycles) (v : (b.hom b).cocycles)
    (hv : (b.hom b).sgn v.val = v.val)
    (len : PreservesLengthLinear (M) (L) (a.cutEndDifference b u v))
    (pure : ∀ n, ClosedStringPowerBounds (M) (L) n
      (barTopLinear (M) (L) (a.cutEndDifference b u v) n))
    (x : (F.C.Hom (F.obj s) (F.obj t)).H) :
    let U := a.toFaceH a ((a.hom a).cls u.val u.property)
    let V := b.toFaceH b ((b.hom b).cls v.val v.property)
    let δ : Module.End k (F.C.Hom (F.obj s) (F.obj t)).H :=
      (F.C.comp _ _ _).mapH₂ V - (F.C.comp _ _ _).mapH₂.flip U
    ∃ j : ℕ, (δ ^ j) x = 0 := by
  apply a.faceEnd_of_cut_primitives b u v hv len _ x
  intro n
  exact barLayer_primitive_of_closed_string_powers (M) (L) n _
    (barTopLinear_d (M) (L) _ len (a.cutEndDifference_comm b u v hv) n) (pure n)

end ExoticS4.MarkedExcision.PageReading
