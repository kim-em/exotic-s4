module

public import ExoticS4.Paper.PagePlacedEndActions
public import ExoticS4.Paper.PageSourceFractions
import all ExoticS4.Lib.Annular.PerverseDG

/-! # Wiring ordinary end comparisons into the completed page quotient

F 3155–3177, X 1998–2024. Identify shifted morphisms between translated tuples
in the finite pretriangulated hull with ordinary bigraded tuple cohomology
classes. Under this identification, precomposition and postcomposition by the
evaluated denominator cycles agree with the ordinary source and target
polynomial actions without sign change. Local nilpotence of the ordinary end
differences therefore discharges `PageEndComparison` and yields all completed
Verdier fraction theorems directly from single-variable or single-face slides.
-/

public noncomputable section

namespace ExoticS4.DetectionPageSewing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Pretriangulated Preadditive Limits TauCeti MvPolynomial
open Strict.LowerWidth
open scoped TensorProduct

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (C : DetectionPageSewing S loops lifts)

local notation "Tests" => SweepAlgebra.oneColorDenominators loops.atPin

/-! ### Ordinary polynomial actions through the evaluated identity class -/

private theorem ordinaryAction_const {V : Type} [AddCommGroup V] [Module k V]
    (F : MvPolynomial (loops.Words × ℤ) ℚ →+* Module.End k V) (r : ℚ) :
    F (MvPolynomial.C r) = algebraMap k _ (algebraMap ℚ k r) :=
  DFunLike.congr_fun (RingHom.ext_rat (F.comp MvPolynomial.C)
    ((algebraMap k (Module.End k V)).comp (algebraMap ℚ k))) r

private theorem targetAction_mul_right (a : S.Tuple) (p : MvPolynomial (loops.Words × ℤ) ℚ) :
    ∀ x y : (C.ordinary.Hom (C.tuple a) (C.tuple a)).H,
      (C.targetFractions a a).ordinaryAction p
          (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a) x y) =
        C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
          ((C.targetFractions a a).ordinaryAction p x) y := by
  have hcomp (x y : (C.ordinary.Hom (C.tuple a) (C.tuple a)).H) :
      (C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple a)).mapH₂ x y =
        C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a) x y :=
    ((C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple a)).cohomologyTensor_tmul x y).symm
  refine MvPolynomial.induction_on p
    (motive := fun f => ∀ x y : (C.ordinary.Hom (C.tuple a) (C.tuple a)).H,
      (C.targetFractions a a).ordinaryAction f
          (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a) x y) =
        C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
          ((C.targetFractions a a).ordinaryAction f x) y)
    (fun r x y => by
      simp only [ordinaryAction_const, Module.algebraMap_end_apply,
        (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)).map_smul₂])
    (fun f g hf hg x y => by
      simp only [map_add, LinearMap.add_apply, hf, hg])
    (fun f w hf x y => by
      simp only [map_mul, mul_apply_eq_comp, C.target_X, hcomp]
      rw [← C.ordinary.cohomologyCategory.compL_assoc (C.tuple a) (C.tuple a) (C.tuple a)
        (C.tuple a) y x (C.ordinaryCoeff a w), hf])

private theorem targetAction_eq_postComp (a b : S.Tuple) (p : MvPolynomial (loops.Words × ℤ) ℚ) :
    let idB := (C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
      (C.ordinary.id (C.tuple b)) (C.ordinary.id_closed (C.tuple b))
    ∀ y : (C.ordinary.Hom (C.tuple a) (C.tuple b)).H,
      (C.ordinary.comp (C.tuple a) (C.tuple b) (C.tuple b)).mapH₂
          ((C.targetFractions b b).ordinaryAction p idB) y =
        (C.targetFractions a b).ordinaryAction p y := by
  let idB := (C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
    (C.ordinary.id (C.tuple b)) (C.ordinary.id_closed (C.tuple b))
  have hcomp (x y) : (C.ordinary.comp (C.tuple a) (C.tuple b) (C.tuple b)).mapH₂ x y =
      C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple b) (C.tuple b) x y :=
    ((C.ordinary.comp (C.tuple a) (C.tuple b) (C.tuple b)).cohomologyTensor_tmul x y).symm
  have hcompBB (x y) : (C.ordinary.comp (C.tuple b) (C.tuple b) (C.tuple b)).mapH₂ x y =
      C.ordinary.cohomologyCategory.compL (C.tuple b) (C.tuple b) (C.tuple b) x y :=
    ((C.ordinary.comp (C.tuple b) (C.tuple b) (C.tuple b)).cohomologyTensor_tmul x y).symm
  refine MvPolynomial.induction_on p
    (motive := fun f => ∀ y : (C.ordinary.Hom (C.tuple a) (C.tuple b)).H,
      (C.ordinary.comp (C.tuple a) (C.tuple b) (C.tuple b)).mapH₂
          ((C.targetFractions b b).ordinaryAction f idB) y =
        (C.targetFractions a b).ordinaryAction f y)
    (fun r y => by
      rw [ordinaryAction_const, ordinaryAction_const, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, hcomp,
        (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple b) (C.tuple b)).map_smul₂,
        C.ordinary.cohomologyCategory.id_compL (C.tuple a) (C.tuple b) y])
    (fun f g hf hg y => by
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hcomp,
        (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple b) (C.tuple b)).map_add₂,
        ← hcomp, ← hcomp, hf, hg])
    (fun f w hf y => calc
      (C.ordinary.comp (C.tuple a) (C.tuple b) (C.tuple b)).mapH₂
          ((C.targetFractions b b).ordinaryAction (f * X w) idB) y
          = C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple b) (C.tuple b)
              (C.ordinary.cohomologyCategory.compL (C.tuple b) (C.tuple b) (C.tuple b)
                (C.ordinaryCoeff b w) ((C.targetFractions b b).ordinaryAction f idB)) y := by
            rw [mul_comm f (X w), map_mul, mul_apply_eq_comp, C.target_X, hcomp, hcompBB]
      _ = C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple b) (C.tuple b)
            (C.ordinaryCoeff b w)
            (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple b) (C.tuple b)
              ((C.targetFractions b b).ordinaryAction f idB) y) :=
            C.ordinary.cohomologyCategory.compL_assoc (C.tuple a) (C.tuple b) (C.tuple b)
              (C.tuple b) y ((C.targetFractions b b).ordinaryAction f idB) (C.ordinaryCoeff b w)
      _ = (C.targetFractions a b).ordinaryAction (X w)
            ((C.targetFractions a b).ordinaryAction f y) := by
            rw [← hcomp ((C.targetFractions b b).ordinaryAction f idB) y, hf y, C.target_X, hcomp]
      _ = (C.targetFractions a b).ordinaryAction (f * X w) y := by
            rw [mul_comm f (X w), map_mul, mul_apply_eq_comp])

private theorem sourceAction_eq_preComp (a b : S.Tuple) (p : MvPolynomial (loops.Words × ℤ) ℚ) :
    let idA := (C.ordinary.Hom (C.tuple a) (C.tuple a)).cls
      (C.ordinary.id (C.tuple a)) (C.ordinary.id_closed (C.tuple a))
    ∀ y : (C.ordinary.Hom (C.tuple a) (C.tuple b)).H,
      (C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple b)).mapH₂
          y ((C.targetFractions a a).ordinaryAction p idA) =
        (C.sourceFractions a b).ordinaryAction p y := by
  let idA := (C.ordinary.Hom (C.tuple a) (C.tuple a)).cls
    (C.ordinary.id (C.tuple a)) (C.ordinary.id_closed (C.tuple a))
  have hcomp (y x) : (C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple b)).mapH₂ y x =
      C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple b) y x :=
    ((C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple b)).cohomologyTensor_tmul y x).symm
  have hcompAA (x y) : (C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple a)).mapH₂ x y =
      C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a) x y :=
    ((C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple a)).cohomologyTensor_tmul x y).symm
  refine MvPolynomial.induction_on p
    (motive := fun f => ∀ y : (C.ordinary.Hom (C.tuple a) (C.tuple b)).H,
      (C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple b)).mapH₂
          y ((C.targetFractions a a).ordinaryAction f idA) =
        (C.sourceFractions a b).ordinaryAction f y)
    (fun r y => by
      rw [ordinaryAction_const, ordinaryAction_const, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, hcomp,
        (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple b) y).map_smul,
        C.ordinary.cohomologyCategory.compL_id (C.tuple a) (C.tuple b) y])
    (fun f g hf hg y => by
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hcomp,
        (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple b) y).map_add,
        ← hcomp, ← hcomp, hf, hg])
    (fun f w hf y => by
      have hmul : (C.targetFractions a a).ordinaryAction (f * X w) idA =
          C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
            ((C.targetFractions a a).ordinaryAction f idA) (C.ordinaryCoeff a w) := calc
        (C.targetFractions a a).ordinaryAction (f * X w) idA
            = (C.targetFractions a a).ordinaryAction f
                (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
                  (C.ordinaryCoeff a w) idA) := by
              rw [map_mul, mul_apply_eq_comp, C.target_X, hcompAA]
        _ = (C.targetFractions a a).ordinaryAction f
              (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
                idA (C.ordinaryCoeff a w)) := by
              rw [C.ordinary.cohomologyCategory.compL_id (C.tuple a) (C.tuple a)
                (C.ordinaryCoeff a w),
                C.ordinary.cohomologyCategory.id_compL (C.tuple a) (C.tuple a)
                (C.ordinaryCoeff a w)]
        _ = C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
              ((C.targetFractions a a).ordinaryAction f idA) (C.ordinaryCoeff a w) :=
              C.targetAction_mul_right a f idA (C.ordinaryCoeff a w)
      calc
        (C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple b)).mapH₂
            y ((C.targetFractions a a).ordinaryAction (f * X w) idA)
            = C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple b) y
                (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
                  ((C.targetFractions a a).ordinaryAction f idA) (C.ordinaryCoeff a w)) := by
              rw [hmul, hcomp]
        _ = C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple b)
              (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple b) y
                ((C.targetFractions a a).ordinaryAction f idA))
              (C.ordinaryCoeff a w) :=
              (C.ordinary.cohomologyCategory.compL_assoc (C.tuple a) (C.tuple a) (C.tuple a)
                (C.tuple b) (C.ordinaryCoeff a w)
                ((C.targetFractions a a).ordinaryAction f idA) y).symm
        _ = (C.sourceFractions a b).ordinaryAction (X w)
              ((C.sourceFractions a b).ordinaryAction f y) := by
              rw [← hcomp (y := y), hf y, C.source_X, hcomp]
        _ = (C.sourceFractions a b).ordinaryAction (f * X w) y := by
              rw [mul_comm f (X w), map_mul, mul_apply_eq_comp])

/-! ### Shifted one-term twisted objects for geometric tuples -/

private abbrev pureTupleObj (a : S.Tuple) (q s : ℤ) :
    DGTwistedObject k (DGAdditiveClosure (DGShiftClosure (DGCat.InternalTranslate C.ordinary))) :=
  DGTwistedObject.ofObj k
    ⟨PUnit, fun _ =>
      (⟨⟨C.tuple a, q⟩, (0 : ℤ) + s⟩ : DGShiftClosure (DGCat.InternalTranslate C.ordinary))⟩

private theorem shifted_ofObj_eq (a : S.Tuple) (q s : ℤ) :
    (DGTwistedObject.shiftFunctor k s).obj
      (DGTwistedObject.ofObj k
        ((DGAdditiveClosure.embedding k).obj
          ((DGShiftClosure.ι k).obj (⟨C.tuple a, q⟩ : DGCat.InternalTranslate C.ordinary)))) =
      C.pureTupleObj a q s :=
  DGTwistedObject.shiftFunctor_obj_ofObj s _

private def hullTupleShiftIso (a : S.Tuple) (q s : ℤ) :
    ((C.hullTuple a q)⟦s⟧).obj ≅ DGHomotopyCategory.of k (C.pureTupleObj a q s) :=
  ((DGTwistedObject.oneSided k (DGCat.InternalTranslate C.ordinary)).ι.commShiftIso s).app
    (C.hullTuple a q) ≪≫
    eqToIso (by
      change ((C.hullTuple a q).obj)⟦s⟧ = _
      rw [hullTuple, DGTwistedObject.shiftFunctor_obj_of]
      exact congrArg (DGHomotopyCategory.of k) (C.shifted_ofObj_eq a q s))

private def itCompEquiv (X Y : DGCat.InternalTranslate C.ordinary) (n : ℤ) :
    DGHom k n X Y ≃ₗ[k] DGCat.InternalTranslate.component X Y n :=
  LinearEquiv.refl k _

private theorem itCompEquiv_castDeg {X Y : DGCat.InternalTranslate C.ordinary} {m n : ℤ}
    (h : m = n) (x : DGHom k m X Y) :
    (C.itCompEquiv X Y n (castDeg k h x)).val = (C.itCompEquiv X Y m x).val := by
  subst h
  simp [castDeg_self]

private theorem it_d_val {X Y : DGCat.InternalTranslate C.ordinary} {m l : ℤ} (hml : m + 1 = l)
    (x : DGHom k m X Y) :
    (C.itCompEquiv X Y l (((dgHomComplex k X Y).d m l).hom x)).val =
      Y.shift.negOnePow • (C.ordinary.Hom X.base Y.base).d (C.itCompEquiv X Y m x).val := by
  subst hml
  change (((DGCat.InternalTranslate.homCochain X Y).d m (m + 1)).hom
    (C.itCompEquiv X Y m x)).val = _
  simp only [DGCat.InternalTranslate.homCochain, CochainComplex.of_d, ModuleCat.hom_ofHom]
  rfl

private theorem it_comp_val {X Y Z : DGCat.InternalTranslate C.ordinary} {p q n : ℤ}
    (h : p + q = n) (f : DGHom k p X Y) (g : DGHom k q Y Z) :
    (C.itCompEquiv X Z n (dgComp k f g h)).val =
      (p * q).negOnePow • C.ordinary.compL X.base Y.base Z.base
        (C.itCompEquiv Y Z q g).val (C.itCompEquiv X Y p f).val := by
  rw [(DGCat.InternalTranslate.dgData C.ordinary).dgComp_toDGCategory]
  rfl

private def pureTupleHomEquiv (a b : S.Tuple) (q r s j n : ℤ) :
    DGHom k n (C.pureTupleObj a q s) (C.pureTupleObj b r j) ≃ₗ[k]
      DGCat.InternalTranslate.component (⟨C.tuple a, q⟩ : DGCat.InternalTranslate C.ordinary)
        ⟨C.tuple b, r⟩ (n + ((0 + j) - (0 + s))) where
  toFun f :=
    C.itCompEquiv ⟨C.tuple a, q⟩ ⟨C.tuple b, r⟩ (n + ((0 + j) - (0 + s)))
      (DGShiftClosure.dgHomEquiv k _ _ n
        (DGAdditiveClosure.dgHomEquiv k _ _ n
          (DGTwistedObject.dgHomEquiv k _ _ n f) PUnit.unit PUnit.unit))
  invFun x :=
    (DGTwistedObject.dgHomEquiv k _ _ n).symm
      ((DGAdditiveClosure.dgHomEquiv k _ _ n).symm fun _ _ =>
        (DGShiftClosure.dgHomEquiv k _ _ n).symm
          ((C.itCompEquiv ⟨C.tuple a, q⟩ ⟨C.tuple b, r⟩ (n + ((0 + j) - (0 + s)))).symm x))
  left_inv f := by
    apply (DGTwistedObject.dgHomEquiv k _ _ n).injective
    apply DGAdditiveClosure.dgHom_ext k
    intro i₁ i₂
    cases i₁; cases i₂
    simp
  right_inv x := by simp
  map_add' f₁ f₂ := by simp
  map_smul' c f := by simp

private theorem pureTupleHomEquiv_apply (a b : S.Tuple) (q r s j n : ℤ)
    (f : DGHom k n (C.pureTupleObj a q s) (C.pureTupleObj b r j)) :
    C.pureTupleHomEquiv a b q r s j n f =
      C.itCompEquiv ⟨C.tuple a, q⟩ ⟨C.tuple b, r⟩ (n + ((0 + j) - (0 + s)))
        (DGShiftClosure.dgHomEquiv k _ _ n
          (DGAdditiveClosure.dgHomEquiv k _ _ n
            (DGTwistedObject.dgHomEquiv k _ _ n f) PUnit.unit PUnit.unit)) :=
  rfl

private theorem pureTupleHomEquiv_d (a b : S.Tuple) (q r s j n : ℤ)
    (f : DGHom k n (C.pureTupleObj a q s) (C.pureTupleObj b r j)) :
    (C.pureTupleHomEquiv a b q r s j (n + 1) (dgDifferential k n f)).val =
      ((j - s).negOnePow * r.negOnePow) •
        (C.ordinary.Hom (C.tuple a) (C.tuple b)).d
          (C.pureTupleHomEquiv a b q r s j n f).val := by
  rw [pureTupleHomEquiv_apply, DGTwistedObject.dgHomEquiv_dgDifferential]
  change (C.itCompEquiv ⟨C.tuple a, q⟩ ⟨C.tuple b, r⟩ (n + 1 + ((0 + j) - (0 + s)))
    (DGShiftClosure.dgHomEquiv k _ _ (n + 1)
      (DGAdditiveClosure.dgHomEquiv k _ _ (n + 1)
        (dgDifferential k n (DGTwistedObject.dgHomEquiv k _ _ n f) +
          n.negOnePow • dgComp k (DGTwistedObject.dgHomEquiv k _ _ n f) 0 rfl -
          dgComp k 0 (DGTwistedObject.dgHomEquiv k _ _ n f) (add_comm 1 n))
        PUnit.unit PUnit.unit))).val = _
  rw [dgComp_zero, zero_dgComp, smul_zero, add_zero, sub_zero,
    DGAdditiveClosure.dgHomEquiv_dgDifferential, DGShiftClosure.dgHomEquiv_dgDifferential,
    map_zsmul_unit]
  have hd := C.it_d_val (X := ⟨C.tuple a, q⟩) (Y := ⟨C.tuple b, r⟩)
    (m := n + ((0 + j) - (0 + s))) (l := n + 1 + ((0 + j) - (0 + s))) (by omega)
    (DGShiftClosure.dgHomEquiv k _ _ n
      (DGAdditiveClosure.dgHomEquiv k _ _ n
        (DGTwistedObject.dgHomEquiv k _ _ n f) PUnit.unit PUnit.unit))
  have hval : (((0 + j) - (0 + s)).negOnePow •
      C.itCompEquiv ⟨C.tuple a, q⟩ ⟨C.tuple b, r⟩ (n + 1 + ((0 + j) - (0 + s)))
        (((dgHomComplex k _ _).d _ _).hom
          (DGShiftClosure.dgHomEquiv k _ _ n
            (DGAdditiveClosure.dgHomEquiv k _ _ n
              (DGTwistedObject.dgHomEquiv k _ _ n f) PUnit.unit PUnit.unit)))).val =
      ((0 + j) - (0 + s)).negOnePow •
        (C.itCompEquiv ⟨C.tuple a, q⟩ ⟨C.tuple b, r⟩ (n + 1 + ((0 + j) - (0 + s)))
          (((dgHomComplex k _ _).d _ _).hom
            (DGShiftClosure.dgHomEquiv k _ _ n
              (DGAdditiveClosure.dgHomEquiv k _ _ n
                (DGTwistedObject.dgHomEquiv k _ _ n f) PUnit.unit PUnit.unit)))).val := by
    simp only [Units.smul_def, AddSubgroupClass.coe_zsmul]
  refine hval.trans ?_
  rw [hd, smul_smul]
  exact congrArg (· • _) (by simp)

private theorem pureTupleHomEquiv_closed {a b : S.Tuple} {q r s j : ℤ}
    {f : DGHom k 0 (C.pureTupleObj a q s) (C.pureTupleObj b r j)}
    (hf : f ∈ dgCycles k (C.pureTupleObj a q s) (C.pureTupleObj b r j)) :
    (C.ordinary.Hom (C.tuple a) (C.tuple b)).d
      (C.pureTupleHomEquiv a b q r s j 0 f).val = 0 := by
  have h0 : (C.pureTupleHomEquiv a b q r s j (0 + 1) (dgDifferential k 0 f)).val = 0 := by
    rw [(mem_dgCycles k).mp hf, map_zero]
    rfl
  rw [C.pureTupleHomEquiv_d a b q r s j 0 f] at h0
  exact (smul_eq_zero_iff_eq ((j - s).negOnePow * r.negOnePow)).mp h0

private theorem pureTupleHomEquiv_mem_boundaries {a b : S.Tuple} {q r s j : ℤ}
    {f : DGHom k 0 (C.pureTupleObj a q s) (C.pureTupleObj b r j)}
    (hf : f ∈ dgCycles k (C.pureTupleObj a q s) (C.pureTupleObj b r j)) :
    f ∈ dgBoundaries k (C.pureTupleObj a q s) (C.pureTupleObj b r j) ↔
      (C.ordinary.Hom (C.tuple a) (C.tuple b)).cls
        (C.pureTupleHomEquiv a b q r s j 0 f).val (C.pureTupleHomEquiv_closed hf) = 0 := by
  let E := C.ordinary.Hom (C.tuple a) (C.tuple b)
  let u : ℤˣ := (j - s).negOnePow * r.negOnePow
  rw [mem_dgBoundaries]
  constructor
  · rintro ⟨h, rfl⟩
    apply (E.cls_eq_zero_iff_exists _ _).mpr
    refine ⟨u • (C.pureTupleHomEquiv a b q r s j (-1) h).val, ?_⟩
    rw [Units.smul_def, map_zsmul, ← Units.smul_def]
    exact (C.pureTupleHomEquiv_d a b q r s j (-1) h).symm
  · intro h0
    obtain ⟨z, hz⟩ := (E.cls_eq_zero_iff_exists _ _).mp h0
    obtain ⟨l, hl, hdl⟩ := E.exists_primitive_of_mem_deg
      (C.pureTupleHomEquiv a b q r s j 0 f).property z hz
    have hl' : l ∈ DGCat.InternalTranslate.component
        (⟨C.tuple a, q⟩ : DGCat.InternalTranslate C.ordinary) ⟨C.tuple b, r⟩
        (-1 + ((0 + j) - (0 + s))) := by
      change l ∈ E.deg (-1 + ((0 + j) - (0 + s)) - (q - r)) (q - r)
      rwa [show -1 + ((0 + j) - (0 + s)) - (q - r) =
        (0 + ((0 + j) - (0 + s)) - (q - r)) - 1 by omega]
    let h := (C.pureTupleHomEquiv a b q r s j (-1)).symm (u⁻¹ • ⟨l, hl'⟩)
    refine ⟨h, (C.pureTupleHomEquiv a b q r s j 0).injective (Subtype.ext ?_)⟩
    refine (C.pureTupleHomEquiv_d a b q r s j (-1) h).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    change u • E.d (u⁻¹ • l) = _
    have hm : E.d (u⁻¹ • l) = u⁻¹ • E.d l := by
      rw [Units.smul_def, Units.smul_def, map_zsmul]
    rw [hm, smul_smul, mul_inv_cancel, one_smul, hdl]

private def pureCycle (a : S.Tuple) (q s : ℤ)
    (z : (C.ordinary.Hom (C.tuple a) (C.tuple a)).ZeroCycle) :
    DGHom k 0 (C.pureTupleObj a q s) (C.pureTupleObj a q s) :=
  (C.pureTupleHomEquiv a a q q s s 0).symm
    ⟨z.val.val, by simpa [DGCat.InternalTranslate.component] using z.property⟩

private theorem pureCycle_val (a : S.Tuple) (q s : ℤ)
    (z : (C.ordinary.Hom (C.tuple a) (C.tuple a)).ZeroCycle) :
    (C.pureTupleHomEquiv a a q q s s 0 (C.pureCycle a q s z)).val = z.val.val := by
  simp [pureCycle]

private theorem pureCycle_mem_dgCycles (a : S.Tuple) (q s : ℤ)
    (z : (C.ordinary.Hom (C.tuple a) (C.tuple a)).ZeroCycle) :
    C.pureCycle a q s z ∈ dgCycles k (C.pureTupleObj a q s) (C.pureTupleObj a q s) := by
  rw [mem_dgCycles]
  apply (C.pureTupleHomEquiv a a q q s s (0 + 1)).injective
  apply Subtype.ext
  rw [C.pureTupleHomEquiv_d a a q q s s 0, C.pureCycle_val, z.val.property,
    smul_zero, map_zero]
  rfl

omit [CharZero k] in
private theorem homOf_conj_eqToHom {E : Type*} [DGCategory k E] {P Q : E} (h : P = Q)
    (x : DGHom k 0 P P) (hx : x ∈ dgCycles k P P)
    (y : DGHom k 0 Q Q) (hy : y ∈ dgCycles k Q Q) (hxy : HEq x y) :
    eqToHom (congrArg (DGHomotopyCategory.of k) h).symm ≫
        DGHomotopyCategory.homOf k x hx ≫
        eqToHom (congrArg (DGHomotopyCategory.of k) h) =
      DGHomotopyCategory.homOf k y hy := by
  subst h
  cases eq_of_heq hxy
  simp

omit [CharZero k] in
private theorem twisted_heq_of_dgHomEquiv {E : Type*} [DGCategory k E]
    {P Q : DGTwistedObject k E} (h : P = Q) (x : DGHom k 0 P P) (y : DGHom k 0 Q Q)
    (hxy : HEq (DGTwistedObject.dgHomEquiv k P P 0 x) (DGTwistedObject.dgHomEquiv k Q Q 0 y)) :
    HEq x y := by
  subst h
  exact heq_of_eq ((DGTwistedObject.dgHomEquiv k P P 0).injective (eq_of_heq hxy))

private def pureHom {a b : S.Tuple} {q r s j : ℤ}
    (f : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧) :
    DGHomotopyCategory.of k (C.pureTupleObj a q s) ⟶
      DGHomotopyCategory.of k (C.pureTupleObj b r j) :=
  (C.hullTupleShiftIso a q s).inv ≫ f.hom ≫ (C.hullTupleShiftIso b r j).hom

private theorem pureHom_hullOfCycle_shift (a : S.Tuple) (q s : ℤ)
    (z : (C.ordinary.Hom (C.tuple a) (C.tuple a)).ZeroCycle) :
    C.pureHom ((C.hullOfCycle a q z)⟦s⟧') =
      DGHomotopyCategory.homOf k (C.pureCycle a q s z) (C.pureCycle_mem_dgCycles a q s z) := by
  let P := DGTwistedObject.oneSided k (DGCat.InternalTranslate C.ordinary)
  have heq : ((C.hullTuple a q).obj)⟦s⟧ = DGHomotopyCategory.of k (C.pureTupleObj a q s) := by
    rw [hullTuple, DGTwistedObject.shiftFunctor_obj_of]
    exact congrArg (DGHomotopyCategory.of k) (C.shifted_ofObj_eq a q s)
  have hnat' : ((P.ι.commShiftIso s).app (C.hullTuple a q)).inv ≫
      ((C.hullOfCycle a q z)⟦s⟧').hom ≫
      ((P.ι.commShiftIso s).app (C.hullTuple a q)).hom ≫ eqToHom heq =
      (C.hullOfCycle a q z).hom⟦s⟧' ≫ eqToHom heq := by
    have hn := (P.ι.commShiftIso s).hom.naturality (C.hullOfCycle a q z)
    dsimp only [Functor.comp_map, ObjectProperty.ι_map] at hn
    change (P.ι.commShiftIso s).inv.app (C.hullTuple a q) ≫
      ((C.hullOfCycle a q z)⟦s⟧').hom ≫
      (P.ι.commShiftIso s).hom.app (C.hullTuple a q) ≫ eqToHom heq = _
    rw [← Category.assoc ((C.hullOfCycle a q z)⟦s⟧').hom, hn,
      Category.assoc, Iso.inv_hom_id_app_assoc]
  have hpure : C.pureHom ((C.hullOfCycle a q z)⟦s⟧') =
      eqToHom heq.symm ≫ (C.hullOfCycle a q z).hom⟦s⟧' ≫ eqToHom heq := by
    simp only [pureHom, hullTupleShiftIso, Iso.trans_inv, Iso.trans_hom, eqToIso.inv,
      eqToIso.hom, Category.assoc]
    exact congrArg (eqToHom heq.symm ≫ ·) hnat'
  rw [hpure]
  unfold hullOfCycle DGCat.InternalTranslate.homOfZeroCycle
  dsimp only [ObjectProperty.homMk_hom]
  rw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf,
    EnrichedFunctor.mapDGHomotopyCategory_map_homOf,
    EnrichedFunctor.mapDGHomotopyCategory_map_homOf,
    DGTwistedObject.shiftFunctor_map_homOf]
  refine homOf_conj_eqToHom (C.shifted_ofObj_eq a q s) _ _ _ _ ?_
  refine twisted_heq_of_dgHomEquiv (C.shifted_ofObj_eq a q s) _ _ (heq_of_eq ?_)
  apply DGAdditiveClosure.dgHom_ext k
  intro i₁ i₂
  obtain rfl : i₁ = PUnit.unit := rfl
  obtain rfl : i₂ = PUnit.unit := rfl
  apply (DGShiftClosure.dgHomEquiv k _ _ 0).injective
  apply (C.itCompEquiv ⟨C.tuple a, q⟩ ⟨C.tuple a, q⟩ (0 + ((0 + s) - (0 + s)))).injective
  apply Subtype.ext
  erw [DGTwistedObject.dgHomEquiv_dgMap_shiftFunctor, DGTwistedObject.dgMap_embedding,
    DGTwistedObject.dgHomEquiv_embeddingHomEquiv, DGAdditiveClosure.dgMap_embedding,
    DGAdditiveClosure.dgHomEquiv_embeddingHomEquiv, DGShiftClosure.dgMap_ι,
    DGShiftClosure.dgHomEquiv_shiftHomEquiv, DGShiftClosure.dgHomEquiv_ιHomEquiv]
  simp only [← castDeg_def]
  exact ((C.itCompEquiv_castDeg _ _).trans (C.itCompEquiv_castDeg _ _)).trans
    (C.pureCycle_val a q s z).symm

private theorem pureTupleHomEquiv_comp_left (a b : S.Tuple) (q r s j : ℤ)
    (z : (C.ordinary.Hom (C.tuple a) (C.tuple a)).ZeroCycle)
    (f : DGHom k 0 (C.pureTupleObj a q s) (C.pureTupleObj b r j)) :
    (C.pureTupleHomEquiv a b q r s j 0 (dgCompZero k (C.pureCycle a q s z) f)).val =
      C.ordinary.compL (C.tuple a) (C.tuple a) (C.tuple b)
        (C.pureTupleHomEquiv a b q r s j 0 f).val z.val.val := by
  rw [pureTupleHomEquiv_apply, dgCompZero_def, DGTwistedObject.dgHomEquiv_dgComp,
    DGAdditiveClosure.dgHomEquiv_dgComp, Fintype.sum_unique, DGShiftClosure.dgHomEquiv_dgComp,
    map_zsmul_unit]
  have hsign : (((0 + j) - (0 + s)) * (0 + ((0 + s) - (0 + s)))).negOnePow = 1 := by
    simp
  rw [hsign, one_smul, C.it_comp_val]
  have hsign2 : ((0 + ((0 + s) - (0 + s))) * (0 + ((0 + j) - (0 + s)))).negOnePow = 1 := by
    simp
  rw [hsign2, one_smul]
  exact congrArg (C.ordinary.compL (C.tuple a) (C.tuple a) (C.tuple b) _) (C.pureCycle_val a q s z)

private theorem pureTupleHomEquiv_comp_right (a b : S.Tuple) (q r s j : ℤ)
    (f : DGHom k 0 (C.pureTupleObj a q s) (C.pureTupleObj b r j))
    (z : (C.ordinary.Hom (C.tuple b) (C.tuple b)).ZeroCycle) :
    (C.pureTupleHomEquiv a b q r s j 0 (dgCompZero k f (C.pureCycle b r j z))).val =
      C.ordinary.compL (C.tuple a) (C.tuple b) (C.tuple b)
        z.val.val (C.pureTupleHomEquiv a b q r s j 0 f).val := by
  rw [pureTupleHomEquiv_apply, dgCompZero_def, DGTwistedObject.dgHomEquiv_dgComp,
    DGAdditiveClosure.dgHomEquiv_dgComp, Fintype.sum_unique, DGShiftClosure.dgHomEquiv_dgComp,
    map_zsmul_unit]
  have hsign : (((0 + j) - (0 + j)) * (0 + ((0 + j) - (0 + s)))).negOnePow = 1 := by
    simp
  rw [hsign, one_smul, C.it_comp_val]
  have hsign2 : ((0 + ((0 + j) - (0 + s))) * (0 + ((0 + j) - (0 + j)))).negOnePow = 1 := by
    simp
  rw [hsign2, one_smul]
  exact congrArg (fun u => C.ordinary.compL (C.tuple a) (C.tuple b) (C.tuple b) u _)
    (C.pureCycle_val b r j z)

/-! ### Hull-to-cohomology transport for shifted tuple Homs -/

/-- Identify shifted morphisms between translated geometric tuples in the
finite pretriangulated hull with ordinary tuple cohomology classes
(F 3155–3177, X 1998–2024). -/
def shiftedHullHomToCohomology (a b : S.Tuple) (q r s j : ℤ) :
    ((C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧) →+
      (C.ordinary.Hom (C.tuple a) (C.tuple b)).H :=
  let E := C.ordinary.Hom (C.tuple a) (C.tuple b)
  let toClass (f : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧) : E.H :=
    let h := DGHomotopyCategory.exists_homOf_eq k (C.pureHom f)
    E.cls (C.pureTupleHomEquiv a b q r s j 0 h.choose).val
      (C.pureTupleHomEquiv_closed h.choose_spec.choose)
  have eq_of_homOf : ∀ {f : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧}
      (g : DGHom k 0 (C.pureTupleObj a q s) (C.pureTupleObj b r j))
      (hg : g ∈ dgCycles k _ _),
      DGHomotopyCategory.homOf k g hg = C.pureHom f →
      toClass f = E.cls (C.pureTupleHomEquiv a b q r s j 0 g).val
        (C.pureTupleHomEquiv_closed hg) := by
    intro f g hg hgf
    let h := DGHomotopyCategory.exists_homOf_eq k (C.pureHom f)
    have hdiff : h.choose - g ∈ dgBoundaries k _ _ :=
      (DGHomotopyCategory.homOf_eq_iff k h.choose_spec.choose hg).mp
        (h.choose_spec.choose_spec.trans hgf.symm)
    have hsub : E.cls (C.pureTupleHomEquiv a b q r s j 0 (h.choose - g)).val
        (C.pureTupleHomEquiv_closed ((dgCycles k _ _).sub_mem h.choose_spec.choose hg)) = 0 :=
      (C.pureTupleHomEquiv_mem_boundaries ((dgCycles k _ _).sub_mem h.choose_spec.choose hg)).mp
        hdiff
    apply sub_eq_zero.mp
    refine Eq.trans ?_ hsub
    refine ((Submodule.mkQ (E.coboundaries.comap E.cocycles.subtype)).map_sub
      ⟨_, C.pureTupleHomEquiv_closed h.choose_spec.choose⟩
      ⟨_, C.pureTupleHomEquiv_closed hg⟩).symm.trans ?_
    exact E.cls_congr _ _ (by simp [map_sub])
  { toFun := toClass
    map_zero' := by
      have hz : DGHomotopyCategory.homOf k (0 : DGHom k 0 (C.pureTupleObj a q s)
          (C.pureTupleObj b r j)) (dgCycles k _ _).zero_mem = C.pureHom (0 : _ ⟶ _) := by
        simp [pureHom]
      exact (eq_of_homOf 0 _ hz).trans (by simp [E, GComplex.cls])
    map_add' := fun f₁ f₂ => by
      obtain ⟨g₁, hg₁, he₁⟩ := DGHomotopyCategory.exists_homOf_eq k (C.pureHom f₁)
      obtain ⟨g₂, hg₂, he₂⟩ := DGHomotopyCategory.exists_homOf_eq k (C.pureHom f₂)
      have hadd : DGHomotopyCategory.homOf k (g₁ + g₂) ((dgCycles k _ _).add_mem hg₁ hg₂) =
          C.pureHom (f₁ + f₂) := by
        rw [DGHomotopyCategory.homOf_add k g₁ g₂ hg₁ hg₂, he₁, he₂]
        change (C.hullTupleShiftIso a q s).inv ≫ f₁.hom ≫ (C.hullTupleShiftIso b r j).hom +
          (C.hullTupleShiftIso a q s).inv ≫ f₂.hom ≫ (C.hullTupleShiftIso b r j).hom =
          (C.hullTupleShiftIso a q s).inv ≫ (f₁.hom + f₂.hom) ≫ (C.hullTupleShiftIso b r j).hom
        simp only [add_comp, comp_add]
      rw [eq_of_homOf (g₁ + g₂) _ hadd, eq_of_homOf g₁ hg₁ he₁, eq_of_homOf g₂ hg₂ he₂]
      refine Eq.trans ?_
        ((Submodule.mkQ (E.coboundaries.comap E.cocycles.subtype)).map_add
          ⟨_, C.pureTupleHomEquiv_closed hg₁⟩ ⟨_, C.pureTupleHomEquiv_closed hg₂⟩)
      exact E.cls_congr _ _ (by simp [map_add]) }

private theorem shiftedHullHomToCohomology_homOf (a b : S.Tuple) (q r s j : ℤ)
    {f : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧}
    (g : DGHom k 0 (C.pureTupleObj a q s) (C.pureTupleObj b r j))
    (hg : g ∈ dgCycles k _ _) (hgf : DGHomotopyCategory.homOf k g hg = C.pureHom f) :
    C.shiftedHullHomToCohomology a b q r s j f =
      (C.ordinary.Hom (C.tuple a) (C.tuple b)).cls
        (C.pureTupleHomEquiv a b q r s j 0 g).val
        (C.pureTupleHomEquiv_closed hg) := by
  let E := C.ordinary.Hom (C.tuple a) (C.tuple b)
  let h := DGHomotopyCategory.exists_homOf_eq k (C.pureHom f)
  have hdiff : h.choose - g ∈ dgBoundaries k _ _ :=
    (DGHomotopyCategory.homOf_eq_iff k h.choose_spec.choose hg).mp
      (h.choose_spec.choose_spec.trans hgf.symm)
  have hsub : E.cls (C.pureTupleHomEquiv a b q r s j 0 (h.choose - g)).val
      (C.pureTupleHomEquiv_closed ((dgCycles k _ _).sub_mem h.choose_spec.choose hg)) = 0 :=
    (C.pureTupleHomEquiv_mem_boundaries ((dgCycles k _ _).sub_mem h.choose_spec.choose hg)).mp
      hdiff
  apply sub_eq_zero.mp
  refine Eq.trans ?_ hsub
  refine ((Submodule.mkQ (E.coboundaries.comap E.cocycles.subtype)).map_sub
    ⟨_, C.pureTupleHomEquiv_closed h.choose_spec.choose⟩
    ⟨_, C.pureTupleHomEquiv_closed hg⟩).symm.trans ?_
  exact E.cls_congr _ _ (by simp [map_sub])

/-- Every shifted hull morphism between translated tuples lands in the
indicated bigraded cohomology summand (F 3155–3177, X 1998–2024). -/
theorem shiftedHullHomToCohomology_mem_Hdeg (a b : S.Tuple) (q r s j : ℤ)
    (f : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧) :
    C.shiftedHullHomToCohomology a b q r s j f ∈
      (C.ordinary.Hom (C.tuple a) (C.tuple b)).Hdeg ((j - s) - (q - r)) (q - r) := by
  obtain ⟨g, hg, hgf⟩ := DGHomotopyCategory.exists_homOf_eq k (C.pureHom f)
  rw [C.shiftedHullHomToCohomology_homOf a b q r s j g hg hgf]
  apply GComplex.cls_mem_Hdeg
  simpa only [DGCat.InternalTranslate.component, zero_add] using
    (C.pureTupleHomEquiv a b q r s j 0 g).property

/-- The hull-to-cohomology map on shifted tuple Homs is injective
(F 3155–3177, X 1998–2024). -/
theorem shiftedHullHomToCohomology_injective (a b : S.Tuple) (q r s j : ℤ) :
    Function.Injective (C.shiftedHullHomToCohomology a b q r s j) := by
  intro f₁ f₂ h
  apply sub_eq_zero.mp
  have h0 : C.shiftedHullHomToCohomology a b q r s j (f₁ - f₂) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨g, hg, hgf⟩ := DGHomotopyCategory.exists_homOf_eq k (C.pureHom (f₁ - f₂))
  rw [C.shiftedHullHomToCohomology_homOf a b q r s j g hg hgf] at h0
  have hp : C.pureHom (f₁ - f₂) = 0 :=
    hgf.symm.trans ((DGHomotopyCategory.homOf_eq_zero_iff k hg).mpr
      ((C.pureTupleHomEquiv_mem_boundaries hg).mpr h0))
  apply ObjectProperty.hom_ext
  have hp' : (C.hullTupleShiftIso a q s).inv ≫
      (f₁ - f₂).hom ≫ (C.hullTupleShiftIso b r j).hom = 0 := hp
  have hp'' : (f₁ - f₂).hom ≫ (C.hullTupleShiftIso b r j).hom = 0 :=
    (cancel_epi (C.hullTupleShiftIso a q s).inv).mp (by simpa using hp')
  exact (cancel_mono (C.hullTupleShiftIso b r j).hom).mp (by simpa using hp'')

/-- Every ordinary cohomology class of the matching bidegree lifts to a
shifted morphism between the translated tuples (F 3155–3177, X 1998–2024). -/
theorem shiftedHullHomToCohomology_surjective_Hdeg (a b : S.Tuple) (q r s j : ℤ)
    {ξ : (C.ordinary.Hom (C.tuple a) (C.tuple b)).H}
    (hξ : ξ ∈ (C.ordinary.Hom (C.tuple a) (C.tuple b)).Hdeg ((j - s) - (q - r)) (q - r)) :
    ∃ f : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧,
      C.shiftedHullHomToCohomology a b q r s j f = ξ := by
  let E := C.ordinary.Hom (C.tuple a) (C.tuple b)
  obtain ⟨x, hx, hdeg, rfl⟩ := E.exists_cls_of_mem_Hdeg hξ
  have hx' : x ∈ DGCat.InternalTranslate.component
      (⟨C.tuple a, q⟩ : DGCat.InternalTranslate C.ordinary) ⟨C.tuple b, r⟩
      (0 + ((0 + j) - (0 + s))) := by
    simpa only [DGCat.InternalTranslate.component, zero_add] using hdeg
  let g := (C.pureTupleHomEquiv a b q r s j 0).symm ⟨x, hx'⟩
  have hg : g ∈ dgCycles k (C.pureTupleObj a q s) (C.pureTupleObj b r j) := by
    rw [mem_dgCycles]
    apply (C.pureTupleHomEquiv a b q r s j (0 + 1)).injective
    apply Subtype.ext
    rw [C.pureTupleHomEquiv_d a b q r s j 0, LinearEquiv.apply_symm_apply, hx,
      smul_zero, map_zero]
    rfl
  let f : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧ :=
    ObjectProperty.homMk
      ((C.hullTupleShiftIso a q s).hom ≫
        DGHomotopyCategory.homOf k g hg ≫
        (C.hullTupleShiftIso b r j).inv)
  refine ⟨f, ?_⟩
  have hgf : DGHomotopyCategory.homOf k g hg = C.pureHom f := by
    simp [pureHom, f, Category.assoc]
  rw [C.shiftedHullHomToCohomology_homOf a b q r s j g hg hgf]
  exact E.cls_congr _ _ (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _))

/-- Precomposition by a shifted denominator arrow corresponds to the ordinary
source polynomial action (F 3161–3177, X 1998–2024). -/
theorem shiftedHullHomToCohomology_precomp_denominator (a b : S.Tuple) (q r s j : ℤ)
    (d : Tests) (f : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧) :
    C.shiftedHullHomToCohomology a b q r s j ((C.denominatorArrow a q d).asHom⟦s⟧' ≫ f) =
      (C.sourceFractions a b).ordinaryAction d.val
        (C.shiftedHullHomToCohomology a b q r s j f) := by
  obtain ⟨g, hg, hgf⟩ := DGHomotopyCategory.exists_homOf_eq k (C.pureHom f)
  let z := C.denominatorCycle a d
  have hcomp : DGHomotopyCategory.homOf k (dgCompZero k (C.pureCycle a q s z) g)
      (dgCompZero_mem_dgCycles k (C.pureCycle_mem_dgCycles a q s z) hg) =
      C.pureHom ((C.denominatorArrow a q d).asHom⟦s⟧' ≫ f) := by
    rw [← DGHomotopyCategory.homOf_comp k (C.pureCycle a q s z) g
        (C.pureCycle_mem_dgCycles a q s z) hg, hgf, ← C.pureHom_hullOfCycle_shift a q s z]
    simp only [pureHom, denominatorArrow, z, Category.assoc, Iso.hom_inv_id_assoc]
    change _ = (C.hullTupleShiftIso a q s).inv ≫
      ((C.hullOfCycle a q (C.denominatorCycle a d)⟦s⟧').hom ≫ f.hom) ≫
      (C.hullTupleShiftIso b r j).hom
    rw [Category.assoc]
  rw [C.shiftedHullHomToCohomology_homOf a b q r s j _ _ hcomp,
    C.shiftedHullHomToCohomology_homOf a b q r s j g hg hgf]
  have hcls := (C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple b)).mapH₂_cls
    (C.pureTupleHomEquiv_closed hg) z.val.property
  refine (GComplex.cls_congr _ _ _ (C.pureTupleHomEquiv_comp_left a b q r s j z g)).trans
    (hcls.symm.trans ?_)
  rw [C.denominatorCycle_class a d]
  exact C.sourceAction_eq_preComp a b d.val _

/-- Postcomposition by a shifted denominator arrow corresponds to the ordinary
target polynomial action (F 3161–3177, X 1998–2024). -/
theorem shiftedHullHomToCohomology_postcomp_denominator (a b : S.Tuple) (q r s j : ℤ)
    (d : Tests) (f : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧) :
    C.shiftedHullHomToCohomology a b q r s j (f ≫ (C.denominatorArrow b r d).asHom⟦j⟧') =
      (C.targetFractions a b).ordinaryAction d.val
        (C.shiftedHullHomToCohomology a b q r s j f) := by
  obtain ⟨g, hg, hgf⟩ := DGHomotopyCategory.exists_homOf_eq k (C.pureHom f)
  let z := C.denominatorCycle b d
  have hcomp : DGHomotopyCategory.homOf k (dgCompZero k g (C.pureCycle b r j z))
      (dgCompZero_mem_dgCycles k hg (C.pureCycle_mem_dgCycles b r j z)) =
      C.pureHom (f ≫ (C.denominatorArrow b r d).asHom⟦j⟧') := by
    rw [← DGHomotopyCategory.homOf_comp k g (C.pureCycle b r j z) hg
        (C.pureCycle_mem_dgCycles b r j z), hgf, ← C.pureHom_hullOfCycle_shift b r j z]
    simp only [pureHom, denominatorArrow, z, Category.assoc, Iso.hom_inv_id_assoc]
    change _ = (C.hullTupleShiftIso a q s).inv ≫
      (f.hom ≫ (C.hullOfCycle b r (C.denominatorCycle b d)⟦j⟧').hom) ≫
      (C.hullTupleShiftIso b r j).hom
    rw [Category.assoc]
  rw [C.shiftedHullHomToCohomology_homOf a b q r s j _ _ hcomp,
    C.shiftedHullHomToCohomology_homOf a b q r s j g hg hgf]
  have hcls := (C.ordinary.comp (C.tuple a) (C.tuple b) (C.tuple b)).mapH₂_cls
    z.val.property (C.pureTupleHomEquiv_closed hg)
  refine (GComplex.cls_congr _ _ _ (C.pureTupleHomEquiv_comp_right a b q r s j g z)).trans
    (hcls.symm.trans ?_)
  rw [C.denominatorCycle_class b d]
  exact C.targetAction_eq_postComp a b d.val _

/-- Under the hull-to-cohomology identification, the categorical end
difference on shifted tuple Homs matches `ordinaryEndDifference`
(F 3161–3177, X 1998–2024). -/
theorem shiftedHullHomToCohomology_endDifference (a b : S.Tuple) (q r s j : ℤ)
    (d : Tests) (f : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧) :
    let u := End.of ((C.denominatorArrow a q d).asHom⟦s⟧')
    let t := (shiftFunctor C.tupleHull j).mapEnd _ (C.denominatorArrow b r d)
    C.shiftedHullHomToCohomology a b q r s j (endDifference u t f) =
      C.ordinaryEndDifference a b d.val (C.shiftedHullHomToCohomology a b q r s j f) := by
  simp only [endDifference, Functor.mapEnd_apply_asHom, map_sub, ordinaryEndDifference,
    LinearMap.sub_apply]
  exact congrArg₂ (· - ·)
    (C.shiftedHullHomToCohomology_postcomp_denominator a b q r s j d f)
    (C.shiftedHullHomToCohomology_precomp_denominator a b q r s j d f)

/-! ### Discharging `PageEndComparison` from ordinary end differences -/

private theorem nilpotentEndDifference_of_sourceIso {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟]
    {A A' B : 𝒟} (u : End A) (u' : End A') (v : End B) (e : A' ≅ A)
    (hu : u'.asHom ≫ e.hom = e.hom ≫ u.asHom) (h : NilpotentEndDifference u' v) :
    NilpotentEndDifference u v := fun x =>
  have commute : Function.Semiconj (fun y : A ⟶ B => e.hom ≫ y)
      (endDifference u v) (endDifference u' v) := fun y => by
    simp only [endDifference, comp_sub, ← Category.assoc, ← hu]
  let ⟨n, hn⟩ := h (e.hom ≫ x)
  ⟨n, (cancel_epi e.hom).mp (by
    simpa only [comp_zero] using (commute.iterate_right n x).trans hn)⟩

/-- Local nilpotence of `ordinaryEndDifference` implies `NilpotentEndDifference`
between any shifted pair of translated geometric tuples (F 3161–3177, X 1998–2024). -/
theorem nilpotentEndDifference_shifted_of_ordinary (a b : S.Tuple) (q r s j : ℤ) (d : Tests)
    (h : ∀ x, ∃ n : ℕ, (C.ordinaryEndDifference a b d.val ^ n) x = 0) :
    NilpotentEndDifference (End.of ((C.denominatorArrow a q d).asHom⟦s⟧'))
      ((shiftFunctor C.tupleHull j).mapEnd _ (C.denominatorArrow b r d)) := by
  let Φ := C.shiftedHullHomToCohomology a b q r s j
  let u := End.of ((C.denominatorArrow a q d).asHom⟦s⟧')
  let t := (shiftFunctor C.tupleHull j).mapEnd _ (C.denominatorArrow b r d)
  have hcomm : Function.Semiconj Φ (endDifference u t) (C.ordinaryEndDifference a b d.val) :=
    C.shiftedHullHomToCohomology_endDifference a b q r s j d
  intro f
  obtain ⟨n, hn⟩ := h (Φ f)
  refine ⟨n, C.shiftedHullHomToCohomology_injective a b q r s j ?_⟩
  rw [map_zero]
  rw [pow_apply_eq_iterate] at hn
  exact (hcomm.iterate_right n f).trans hn

/-- Local nilpotence of `ordinaryEndDifference` implies both adjacent
`NilpotentEndDifference` conditions in `PageEndComparison`
(F 3161–3177, X 1998–2024). -/
theorem nilpotentEndDifference_of_ordinaryEndDifference (a b : S.Tuple) (q r j : ℤ) (d : Tests)
    (h : ∀ x, ∃ n : ℕ, (C.ordinaryEndDifference a b d.val ^ n) x = 0) :
    let u := C.denominatorArrow a q d
    let t := (shiftFunctor C.tupleHull j).mapEnd _ (C.denominatorArrow b r d)
    NilpotentEndDifference u t ∧ NilpotentEndDifference (End.of (u.asHom⟦1⟧')) t := by
  let e := (shiftFunctorZero C.tupleHull ℤ).app (C.hullTuple a q)
  refine ⟨nilpotentEndDifference_of_sourceIso _ _ _ e
      ((shiftFunctorZero C.tupleHull ℤ).hom.naturality _)
      (C.nilpotentEndDifference_shifted_of_ordinary a b q r 0 j d h),
    C.nilpotentEndDifference_shifted_of_ordinary a b q r 1 j d h⟩

/-- Elementwise local nilpotence of `ordinaryEndDifference` on every admitted
one-color denominator discharges `PageEndComparison` at all internal shifts
(F 3155–3177, X 1998–2024). -/
theorem pageEndComparison_of_ordinary (b : S.Tuple) (r : ℤ)
    (h : ∀ (a : S.Tuple) (d : Tests) x, ∃ n : ℕ, (C.ordinaryEndDifference a b d.val ^ n) x = 0) :
    C.PageEndComparison b r :=
  fun a q j d => C.nilpotentEndDifference_of_ordinaryEndDifference a b q r j d (h a d)

/-- Single-variable local nilpotence of `ordinaryEndDifference` discharges
`PageEndComparison` at every internal shift (F 3155–3177, X 1998–2024). -/
theorem pageEndComparison_of_variables (b : S.Tuple) (r : ℤ)
    (h : ∀ (a : S.Tuple) (i : loops.Words × ℤ) x,
      ∃ n : ℕ, (C.ordinaryEndDifference a b (X i) ^ n) x = 0) :
    C.PageEndComparison b r :=
  C.pageEndComparison_of_ordinary b r fun a d =>
    C.ordinaryPolynomial_endComparison a b d.val fun i _ => h a i

/-- Only non-contractible based page loops require single-variable local
nilpotence to discharge `PageEndComparison`; contractible loops act with zero
difference on every tuple Hom (F 3155–3177, X 1998–2024). -/
theorem pageEndComparison_of_nonIdentity_variables (b : S.Tuple) (r : ℤ)
    (h : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∀ x, ∃ m : ℕ, (C.ordinaryEndDifference a b (X (w, n)) ^ m) x = 0) :
    C.PageEndComparison b r :=
  C.pageEndComparison_of_variables b r fun a i x => by
    by_cases hw : KnotBar.pathClass i.1.2.val = 1
    · refine ⟨1, ?_⟩
      simp [C.ordinaryEndDifference_identityWord a b i.1 hw i.2]
    · exact h a i.1 i.2 hw x

/-! ### Conditional Verdier fraction theorems given variable and face-slide local nilpotence -/

/-- Target fractions in the completed page quotient from single-variable
local nilpotence (F 3155–3177, X 1998–2024). -/
theorem pageQuotient_fractions_of_variables (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : ∀ (a : S.Tuple) (i : loops.Words × ℤ) x,
      ∃ n : ℕ, (C.ordinaryEndDifference a b (X i) ^ n) x = 0) :
    let Q := C.pageQuotientFunctor
    let B := C.hullTuple b r
    (∀ f : Q.obj A ⟶ Q.obj B, ∃ (d : C.targetDenominators b r) (x : A ⟶ B),
      f ≫ Q.map d.val.asHom = Q.map x) ∧
    (∀ x y : A ⟶ B, Q.map x = Q.map y ↔
      ∃ d : C.targetDenominators b r, x ≫ d.val.asHom = y ≫ d.val.asHom) :=
  C.pageQuotient_fractions A b r (C.pageEndComparison_of_variables b r h)

/-- Target fractions in the completed page quotient from single-variable
local nilpotence on non-contractible loops (F 3155–3177, X 1998–2024). -/
theorem pageQuotient_fractions_of_nonIdentity_variables (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∀ x, ∃ m : ℕ, (C.ordinaryEndDifference a b (X (w, n)) ^ m) x = 0) :
    let Q := C.pageQuotientFunctor
    let B := C.hullTuple b r
    (∀ f : Q.obj A ⟶ Q.obj B, ∃ (d : C.targetDenominators b r) (x : A ⟶ B),
      f ≫ Q.map d.val.asHom = Q.map x) ∧
    (∀ x y : A ⟶ B, Q.map x = Q.map y ↔
      ∃ d : C.targetDenominators b r, x ≫ d.val.asHom = y ≫ d.val.asHom) :=
  C.pageQuotient_fractions A b r (C.pageEndComparison_of_nonIdentity_variables b r h)

/-- Source fractions in the completed page quotient from single-variable
local nilpotence (F 3155–3177, X 1998–2024). -/
theorem pageQuotient_sourceFractions_of_variables (a b : S.Tuple) (q r : ℤ)
    (h : ∀ (c : S.Tuple) (i : loops.Words × ℤ) x,
      ∃ n : ℕ, (C.ordinaryEndDifference c b (X i) ^ n) x = 0) :
    let Q := C.pageQuotientFunctor
    let A := C.hullTuple a q
    let B := C.hullTuple b r
    (∀ f : Q.obj A ⟶ Q.obj B, ∃ (s : C.targetDenominators a q) (y : A ⟶ B),
      Q.map s.val.asHom ≫ f = Q.map y) ∧
    (∀ x y : A ⟶ B, Q.map x = Q.map y ↔
      ∃ s : C.targetDenominators a q, s.val.asHom ≫ x = s.val.asHom ≫ y) :=
  C.pageQuotient_sourceFractions a b q r (C.pageEndComparison_of_variables b r h)

/-- Both target and source single-polynomial fractions in the completed page
quotient from single-variable local nilpotence (F 3155–3177, X 1998–2024). -/
theorem pageQuotient_polynomialFractions_of_variables (a b : S.Tuple) (q r : ℤ)
    (h : ∀ (c : S.Tuple) (i : loops.Words × ℤ) x,
      ∃ n : ℕ, (C.ordinaryEndDifference c b (X i) ^ n) x = 0) :
    let Q := C.pageQuotientFunctor
    let A := C.hullTuple a q
    let B := C.hullTuple b r
    (∀ f : Q.obj A ⟶ Q.obj B,
      (∃ (d : Tests) (x : A ⟶ B), f ≫ Q.map (C.denominatorArrow b r d).asHom = Q.map x) ∧
      (∃ (d : Tests) (x : A ⟶ B), Q.map (C.denominatorArrow a q d).asHom ≫ f = Q.map x)) ∧
    (∀ x y : A ⟶ B,
      (Q.map x = Q.map y ↔ ∃ d : Tests, x ≫ (C.denominatorArrow b r d).asHom =
        y ≫ (C.denominatorArrow b r d).asHom) ∧
      (Q.map x = Q.map y ↔ ∃ d : Tests, (C.denominatorArrow a q d).asHom ≫ x =
        (C.denominatorArrow a q d).asHom ≫ y)) :=
  C.pageQuotient_polynomialFractions a b q r (C.pageEndComparison_of_variables b r h)

/-- Both target and source single-polynomial fractions in the completed page
quotient from single-variable local nilpotence on non-contractible loops
(F 3155–3177, X 1998–2024). -/
theorem pageQuotient_polynomialFractions_of_nonIdentity_variables (a b : S.Tuple) (q r : ℤ)
    (h : ∀ (c : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∀ x, ∃ m : ℕ, (C.ordinaryEndDifference c b (X (w, n)) ^ m) x = 0) :
    let Q := C.pageQuotientFunctor
    let A := C.hullTuple a q
    let B := C.hullTuple b r
    (∀ f : Q.obj A ⟶ Q.obj B,
      (∃ (d : Tests) (x : A ⟶ B), f ≫ Q.map (C.denominatorArrow b r d).asHom = Q.map x) ∧
      (∃ (d : Tests) (x : A ⟶ B), Q.map (C.denominatorArrow a q d).asHom ≫ f = Q.map x)) ∧
    (∀ x y : A ⟶ B,
      (Q.map x = Q.map y ↔ ∃ d : Tests, x ≫ (C.denominatorArrow b r d).asHom =
        y ≫ (C.denominatorArrow b r d).asHom) ∧
      (Q.map x = Q.map y ↔ ∃ d : Tests, (C.denominatorArrow a q d).asHom ≫ x =
        (C.denominatorArrow a q d).asHom ≫ y)) :=
  C.pageQuotient_polynomialFractions a b q r (C.pageEndComparison_of_nonIdentity_variables b r h)

/-- Discharging `PageEndComparison` from tensor presentations of ordinary
tuple Homs and single-face local nilpotence on non-contractible loops
(F 3155–3177, X 1998–2024). -/
theorem pageEndComparison_of_face (b : S.Tuple) (r : ℤ)
    (presentation : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
        (placeHom : ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H ⊗[k] V
          →ₗ[k] (C.ordinary.Hom (C.tuple a) (C.tuple b)).H),
        Function.Surjective placeHom ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          ((C.reading b w).coeff n) y ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (C.ordinaryCoeff b (w, n)) (placeHom (y ⊗ₜ[k] z))) ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          y ((C.reading a w).coeff n) ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (placeHom (y ⊗ₜ[k] z)) (C.ordinaryCoeff a (w, n))))
    (faceSlide : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∀ y, ∃ m : ℕ, ((C.faceEndDifference a b w n) ^ m) y = 0) :
    C.PageEndComparison b r :=
  C.pageEndComparison_of_nonIdentity_variables b r fun a w n hw => by
    obtain ⟨V, _, _, placeHom, covers, target, source⟩ := presentation a w n hw
    exact C.ordinaryVariable_of_face a b w n placeHom covers target source (faceSlide a w n hw)

/-- Target fractions in the completed page quotient from tensor presentations
of ordinary tuple Homs and single-face local nilpotence
(F 3155–3177, X 1998–2024). -/
theorem pageQuotient_fractions_of_face (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (presentation : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
        (placeHom : ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H ⊗[k] V
          →ₗ[k] (C.ordinary.Hom (C.tuple a) (C.tuple b)).H),
        Function.Surjective placeHom ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          ((C.reading b w).coeff n) y ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (C.ordinaryCoeff b (w, n)) (placeHom (y ⊗ₜ[k] z))) ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          y ((C.reading a w).coeff n) ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (placeHom (y ⊗ₜ[k] z)) (C.ordinaryCoeff a (w, n))))
    (faceSlide : ∀ (a : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∀ y, ∃ m : ℕ, ((C.faceEndDifference a b w n) ^ m) y = 0) :
    let Q := C.pageQuotientFunctor
    let B := C.hullTuple b r
    (∀ f : Q.obj A ⟶ Q.obj B, ∃ (d : C.targetDenominators b r) (x : A ⟶ B),
      f ≫ Q.map d.val.asHom = Q.map x) ∧
    (∀ x y : A ⟶ B, Q.map x = Q.map y ↔
      ∃ d : C.targetDenominators b r, x ≫ d.val.asHom = y ≫ d.val.asHom) :=
  C.pageQuotient_fractions A b r (C.pageEndComparison_of_face b r presentation faceSlide)

/-- Source fractions in the completed page quotient from tensor presentations
of ordinary tuple Homs and single-face local nilpotence
(F 3155–3177, X 1998–2024). -/
theorem pageQuotient_sourceFractions_of_face (a b : S.Tuple) (q r : ℤ)
    (presentation : ∀ (c : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
        (placeHom : ((S.pageMarking.face w.1).C.Hom (pageEntry c w.1) (pageEntry b w.1)).H ⊗[k] V
          →ₗ[k] (C.ordinary.Hom (C.tuple c) (C.tuple b)).H),
        Function.Surjective placeHom ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          ((C.reading b w).coeff n) y ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (C.ordinaryCoeff b (w, n)) (placeHom (y ⊗ₜ[k] z))) ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          y ((C.reading c w).coeff n) ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (placeHom (y ⊗ₜ[k] z)) (C.ordinaryCoeff c (w, n))))
    (faceSlide : ∀ (c : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∀ y, ∃ m : ℕ, ((C.faceEndDifference c b w n) ^ m) y = 0) :
    let Q := C.pageQuotientFunctor
    let A := C.hullTuple a q
    let B := C.hullTuple b r
    (∀ f : Q.obj A ⟶ Q.obj B, ∃ (s : C.targetDenominators a q) (y : A ⟶ B),
      Q.map s.val.asHom ≫ f = Q.map y) ∧
    (∀ x y : A ⟶ B, Q.map x = Q.map y ↔
      ∃ s : C.targetDenominators a q, s.val.asHom ≫ x = s.val.asHom ≫ y) :=
  C.pageQuotient_sourceFractions a b q r (C.pageEndComparison_of_face b r presentation faceSlide)

/-- Both target and source single-polynomial fractions in the completed page
quotient from tensor presentations of ordinary tuple Homs and single-face
local nilpotence (F 3155–3177, X 1998–2024). -/
theorem pageQuotient_polynomialFractions_of_face (a b : S.Tuple) (q r : ℤ)
    (presentation : ∀ (c : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
        (placeHom : ((S.pageMarking.face w.1).C.Hom (pageEntry c w.1) (pageEntry b w.1)).H ⊗[k] V
          →ₗ[k] (C.ordinary.Hom (C.tuple c) (C.tuple b)).H),
        Function.Surjective placeHom ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          ((C.reading b w).coeff n) y ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (C.ordinaryCoeff b (w, n)) (placeHom (y ⊗ₜ[k] z))) ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          y ((C.reading c w).coeff n) ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (placeHom (y ⊗ₜ[k] z)) (C.ordinaryCoeff c (w, n))))
    (faceSlide : ∀ (c : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∀ y, ∃ m : ℕ, ((C.faceEndDifference c b w n) ^ m) y = 0) :
    let Q := C.pageQuotientFunctor
    let A := C.hullTuple a q
    let B := C.hullTuple b r
    (∀ f : Q.obj A ⟶ Q.obj B,
      (∃ (d : Tests) (x : A ⟶ B), f ≫ Q.map (C.denominatorArrow b r d).asHom = Q.map x) ∧
      (∃ (d : Tests) (x : A ⟶ B), Q.map (C.denominatorArrow a q d).asHom ≫ f = Q.map x)) ∧
    (∀ x y : A ⟶ B,
      (Q.map x = Q.map y ↔ ∃ d : Tests, x ≫ (C.denominatorArrow b r d).asHom =
        y ≫ (C.denominatorArrow b r d).asHom) ∧
      (Q.map x = Q.map y ↔ ∃ d : Tests, (C.denominatorArrow a q d).asHom ≫ x =
        (C.denominatorArrow a q d).asHom ≫ y)) :=
  C.pageQuotient_polynomialFractions a b q r
    (C.pageEndComparison_of_face b r presentation faceSlide)

end ExoticS4.DetectionPageSewing
