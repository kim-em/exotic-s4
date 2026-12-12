module

public import ExoticS4.Paper.SeamCylinderCuts
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Good reduction of the two fixed page cylinders

X 8121–8125 concerns equality of two classes on the original page before
localization. Rational equality of two fixed integral classes has a single
integer annihilator, even if the entire module has unbounded torsion.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.SeamVolume

variable {V : Type} [AddCommGroup V]

/-- A common integer clearing the fixed difference of the two marked
classes (X 8121–8125). -/
structure ClearedPair (x y : V) where
  /-- Positive integer to invert for this particular pair of classes. -/
  denominator : ℕ
  positive : 0 < denominator
  kills : denominator • (x - y) = 0

namespace ClearedPair

variable {x y : V}

/-- An explicit localization of the integral group in which the two
original classes agree (X 8121–8124). -/
theorem away (d : ClearedPair x y) :
    let loc := LocalizedModule.mkLinearMap (Submonoid.powers (d.denominator : ℤ)) V
    loc x = loc y :=
  LocalizedModule.mk_eq.mpr
    ⟨⟨(d.denominator : ℤ), Submonoid.mem_powers _⟩, by
      simpa [Submonoid.smul_def, nsmul_sub, sub_eq_zero] using d.kills⟩

/-- Specialize to any coefficient module in which the clearing integer is
a unit. This includes further maps from the localized page into the
pure-color lattice (X 8123–8125). -/
theorem specialize (d : ClearedPair x y) {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    (invertible : IsUnit (d.denominator : R)) (f : V →+ W) : f x = f y :=
  (IsUnit.smul_left_cancel invertible).mp (by
    simpa only [Nat.cast_smul_eq_nsmul, map_nsmul] using
      congrArg f (sub_eq_zero.mp ((nsmul_sub _ _ _).symm.trans d.kills)))

/-- Applies to any reduction of the integral cohomology, followed for
example by a pure-color map into the separated lattice. Only prime divisors
of the exhibited denominator have to be excluded (X 8123–8125). -/
theorem reduce (d : ClearedPair x y) (p : ℕ) [Fact p.Prime] (good : p ∉ d.denominator.primeFactors)
    {W : Type} [AddCommGroup W] [Module (ZMod p) W] (f : V →+ W) : f x = f y := by
  have hn : (d.denominator : ZMod p) ≠ 0 := fun h => good
    ((Fact.out : Nat.Prime p).mem_primeFactors ((ZMod.natCast_eq_zero_iff _ _).mp h) d.positive.ne')
  exact d.specialize (isUnit_iff_ne_zero.mpr hn) f

end ClearedPair

/-- Localization at the nonzero integers detects precisely the torsion
in a fixed difference. No finite generation or common bound for all
classes is required (X 8121–8125). -/
theorem exists_cleared {x y : V}
    (h : LocalizedModule.mkLinearMap (nonZeroDivisors ℤ) V x =
      LocalizedModule.mkLinearMap (nonZeroDivisors ℤ) V y) : Nonempty (ClearedPair x y) := by
  obtain ⟨n, hn⟩ := LocalizedModule.mk_eq.mp h
  exact ⟨⟨(n : ℤ).natAbs, Int.natAbs_pos.mpr (nonZeroDivisors.coe_ne_zero n),
    natAbs_nsmul_eq_zero.mpr ((zsmul_sub _ _ _).trans (sub_eq_zero.mpr
      (by simpa only [one_smul, Submonoid.smul_def] using hn)))⟩⟩

/-- Rationalize the underlying abelian group of integral page cohomology. -/
abbrev RationalPageGroup (A : Type) [AddCommGroup A] := LocalizedModule (nonZeroDivisors ℤ) A

/-- Map an integral class to its rationalization using integer multiples
in the underlying abelian group. -/
abbrev toRationalPage (x : V) : RationalPageGroup V :=
  LocalizedModule.mkLinearMap (nonZeroDivisors ℤ) V x

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {M : PolygonData S} {s : Sheets M}

/-- Integral horizontal cuts on the original face with the actual page
module and empty class, prior to change of coefficients (X 8121–8123). -/
structure IntegralPageData where
  /-- Integral dg face of the horizontal cut on Y (X 8121–8123). -/
  face : DGCat ℤ
  /-- Object of the integral face occupied by the vacuum. -/
  pt : face.Obj
  /-- Integral left module for the original page O. -/
  page : face.LeftModule
  /-- Integral vacuum on which both sheet stacks act. -/
  empty : (page.obj pt).H
  /-- Integral numerator and denominator before inverting the slot classes. -/
  raw : Bool → (face.Hom pt pt).H

/-- The eight core and eleven slot identities on an integral face, retaining
both cable ends separately. The two integral stacks are defined by composing
these letters, rather than supplied as unrelated classes (X 8097–8113, 8121–8123). -/
structure IntegralSheetData where
  /-- The integral dg face of the horizontal cut (X 8121–8123). -/
  face : DGCat ℤ
  /-- The object occupied by the integral vacuum. -/
  pt : face.Obj
  /-- The original integral page module before slot localization. -/
  page : face.LeftModule
  /-- The integral empty-filling class. -/
  empty : (page.obj pt).H
  /-- The eight integral core identities, with separate cable ends. -/
  core : Fin 8 → (face.Hom pt pt).H
  /-- The eleven integral paired slot identities. -/
  slot : Fin 11 → (face.Hom pt pt).H

/-- The integral numerator and denominator are the same ordered sheet words
used on the characteristic-zero face (X 8121–8123). -/
def IntegralSheetData.pageData (z : IntegralSheetData) : IntegralPageData where
  face := z.face
  pt := z.pt
  page := z.page
  empty := z.empty
  raw := sheetWord z.face z.pt z.core z.slot

/-- The two integral classes whose difference is to be cleared. -/
def IntegralPageData.value (z : IntegralPageData) (b : Bool) : (z.page.obj z.pt).H :=
  (z.page.act z.pt z.pt).mapH₂ (z.raw b) z.empty

/-- The horizontal integral marking of the original two cylinders. Its
two evaluations specialize to the prescribed unlocalized characteristic-zero
actions (X 8121–8123). -/
structure IntegralPage (c : PageCylinderCut s) extends IntegralPageData where
  /-- Characteristic-zero realization of the rationalized integral page classes. -/
  realize : RationalPageGroup (page.obj pt).H →
    (S.eval.capNeg.obj S.eval.face.vacObj).H
  faithful : Function.Injective realize
  marked : ∀ b, realize (toRationalPage
    ((page.act pt pt).mapH₂ (raw b) empty)) = onEmpty (c.raw b)

open scoped TensorProduct

/-- Additive structure inherited from localization of the underlying abelian group. -/
local instance rationalPageAdd (A : Type) [AddCommGroup A] : AddCommGroup (RationalPageGroup A) :=
  inferInstanceAs (AddCommGroup (LocalizedModule (nonZeroDivisors ℤ) A))

/-- Rational scalars on integral cohomology localized at the nonzero integers. -/
local instance rationalPageModule (A : Type) [AddCommGroup A] : Module ℚ (RationalPageGroup A) :=
  LocalizedModule.moduleOfIsLocalization (S := nonZeroDivisors ℤ) (M := A) (T := ℚ)

/-- In a genuine change of coefficients from the rational page, faithfulness
on the rationalized integral classes follows from scalar extension over
the field ℚ (X 8121–8125). -/
def IntegralPage.ofScalarExtension (c : PageCylinderCut s) (z : IntegralPageData)
    (e : (k ⊗[ℚ] RationalPageGroup (z.page.obj z.pt).H) ≃ₗ[k]
      (S.eval.capNeg.obj S.eval.face.vacObj).H)
    (mark : ∀ b, e (1 ⊗ₜ[ℚ] toRationalPage (z.value b)) =
      onEmpty (c.raw b)) : IntegralPage c where
  toIntegralPageData := z
  realize x := e (1 ⊗ₜ[ℚ] x)
  faithful := fun x y h => sub_eq_zero.mp <|
    (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ _ (A := k) (x - y)).mp <| by
      rw [TensorProduct.tmul_sub, sub_eq_zero]
      exact e.injective h
  marked := mark

/-- Construct the integral marking from individual sheet comparisons and
one change-of-coefficients comparison for the page action. The cable composite
and both full words are derived. The supplied module comparison must concern
the original page, before slot localization (X 8121–8125). -/
def IntegralPage.ofSheetScalarExtension {c : SheetCuts M} (p : HorizontalPage c)
    (z : IntegralSheetData)
    (read : (z.face.Hom z.pt z.pt).H → FaceEnd S)
    (read_id : read (z.face.cohomologyCategory.id z.pt) =
      S.eval.face.C.cohomologyCategory.id S.eval.face.vacObj)
    (read_comp : ∀ x y, read (z.face.cohomologyCategory.compL z.pt z.pt z.pt x y) =
      S.eval.face.C.cohomologyCategory.compL _ _ _ (read x) (read y))
    (core_read : ∀ i, read (z.core i) = c.faceCore i)
    (slot_read : ∀ e, read (z.slot e) = c.faceSlot e)
    (e : (k ⊗[ℚ] RationalPageGroup (z.page.obj z.pt).H) ≃ₗ[k]
      (S.eval.capNeg.obj S.eval.face.vacObj).H)
    (action : ∀ a, e (1 ⊗ₜ[ℚ] toRationalPage
      ((z.page.act z.pt z.pt).mapH₂ a z.empty)) = onEmpty (read a)) : IntegralPage p.cut :=
  .ofScalarExtension p.cut z.pageData e fun b =>
    (action _).trans (congrArg (onEmpty (S := S))
      (map_sheetWord read read_id read_comp z.core z.slot c.faceCore c.faceSlot
        core_read slot_read b))

/-- The *same* two integral actions agree after excluding finitely many
primes. The witnesses also give the integral localization and all
additive pure-color specializations via `ClearedPair.away` and
`ClearedPair.reduce` (X 8121–8125). -/
theorem IntegralPage.good_reduction {c : PageCylinderCut s} (z : IntegralPage c) :
    Nonempty (ClearedPair ((z.page.act z.pt z.pt).mapH₂ (z.raw true) z.empty)
      ((z.page.act z.pt z.pt).mapH₂ (z.raw false) z.empty)) :=
  exists_cleared (z.faithful ((z.marked true).trans (c.raw_eq.trans (z.marked false).symm)))

end ExoticS4.SeamVolume
