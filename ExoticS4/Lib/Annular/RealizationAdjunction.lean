module

public import ExoticS4.Lib.Annular.CharacterShiftReading
public import ExoticS4.Lib.Annular.DerivedAdjunction
public import ExoticS4.Lib.Annular.GeometricCut
public import ExoticS4.Lib.Annular.VacuumCharacters
public import ExoticS4.Lib.Annular.VacuumSections
public import ExoticS4.Spikes.AnnularUnit
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Derived adjunction, bigraded shifts, and vanishing of character lifts

In X 4316–4353 and X 4923–4929, the annular realization functor `L` is exact and
preserves the internal grading, with right adjoint `R` and `D = R(1)`. By
adjunction, `RΓ(J, D)` computes `End(1) = k`, so in every nonzero perverse
degree `n` and rotation weight `q` the Hom space from `L(k_q[-n])` to `1`
vanishes.

This module proves two derivations of that vanishing:
1. For any dg functor `F : C₀ → C`, restriction strictly commutes with bigraded
   shifts (`derivedRestrictRight_bidegShiftIso`), so derived induction commutes
   with bigraded shifts (`derivedInduceRight_bidegShiftIso`) and the adjunction
   `F.derivedInduceRight ⊣ F.derivedRestrictRight` identifies
   `Hom(F.derivedInduceRight (u₀[a]⟨b⟩), one)` with `H^{-a, -b}(Hom_C(F(u₀), one))`
   (`derivedInduceBidegShiftHomEquiv`). When `F(u₀) = one` and `k → End(1)` is a
   quasi-isomorphism, this Hom space vanishes in every nonzero perverse degree.
2. On `GradedArcCoordinates.Compact`, cohomological shift `shiftCompact` and
   rotation-character twist `twistCompact` produce every `vacuumLift n q` from
   the trivial representation `unit` (`vacuumLiftIsoShiftTwist`). Any
   `DefectRealization` whose realization `L` intertwines `shiftCompact 1` with
   `derivedBidegShift 1 0` and `twistCompact 1` with `derivedBidegShift 2 (-2)`
   (`GradedRealizationCompat`) satisfies
   `L(vacuumLift n q) ≅ one[-(n - 2q)]⟨-2q⟩` and
   `Hom(vacuumLift n q, D) ≃ H^{n - 2q, 2q}(End(1))` for all `n, q : ℤ`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4

open CategoryTheory CategoryTheory.Limits DerivedCategory TauCeti
open scoped TensorProduct

section DGAdjunction

variable {k : Type} [Field k] {C₀ C : DGCat k}

/-- Restricting a right dg module along a dg functor strictly commutes with
bigraded shifts (X 4330–4332). -/
def DGCat.DGFunctor.restrictRightBidegShiftIso (F : DGCat.DGFunctor C₀ C) (a b : ℤ) :
    C.bidegShiftFunctor a b ⋙ F.restrictRightFunctor ≅
      F.restrictRightFunctor ⋙ C₀.bidegShiftFunctor a b :=
  NatIso.ofComponents
    (fun M =>
      { hom :=
          { app := fun x => GComplex.Hom.id ((M.obj (F.obj x)).bidegShift a b)
            natural := fun _ _ _ _ => rfl }
        inv :=
          { app := fun x => GComplex.Hom.id ((M.obj (F.obj x)).bidegShift a b)
            natural := fun _ _ _ _ => rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ => rfl)

/-- Derived restriction along a dg functor commutes with derived bigraded shifts
(X 4330–4332). -/
def DGCat.DGFunctor.derivedRestrictRightBidegShiftIso (F : DGCat.DGFunctor C₀ C) (a b : ℤ) :
    C.derivedBidegShift a b ⋙ F.derivedRestrictRight ≅
      F.derivedRestrictRight ⋙ C₀.derivedBidegShift a b := by
  let Q := C.rightModuleQuasiIso.Q
  let Q₀ := C₀.rightModuleQuasiIso.Q
  letI : Localization.Lifting Q C.rightModuleQuasiIso
      ((C.bidegShiftFunctor a b ⋙ F.restrictRightFunctor) ⋙ Q₀)
      (C.derivedBidegShift a b ⋙ F.derivedRestrictRight) :=
    ⟨(Functor.associator Q (C.derivedBidegShift a b) F.derivedRestrictRight).symm ≪≫
      Functor.isoWhiskerRight (C.derivedBidegShiftFac a b) F.derivedRestrictRight ≪≫
      Functor.associator (C.bidegShiftFunctor a b) Q F.derivedRestrictRight ≪≫
      Functor.isoWhiskerLeft (C.bidegShiftFunctor a b) F.derivedRestrictRightFac ≪≫
      (Functor.associator (C.bidegShiftFunctor a b) F.restrictRightFunctor Q₀).symm⟩
  letI : Localization.Lifting Q C.rightModuleQuasiIso
      ((F.restrictRightFunctor ⋙ C₀.bidegShiftFunctor a b) ⋙ Q₀)
      (F.derivedRestrictRight ⋙ C₀.derivedBidegShift a b) :=
    ⟨(Functor.associator Q F.derivedRestrictRight (C₀.derivedBidegShift a b)).symm ≪≫
      Functor.isoWhiskerRight F.derivedRestrictRightFac (C₀.derivedBidegShift a b) ≪≫
      Functor.associator F.restrictRightFunctor Q₀ (C₀.derivedBidegShift a b) ≪≫
      Functor.isoWhiskerLeft F.restrictRightFunctor (C₀.derivedBidegShiftFac a b) ≪≫
      (Functor.associator F.restrictRightFunctor (C₀.bidegShiftFunctor a b) Q₀).symm⟩
  exact Localization.liftNatIso Q C.rightModuleQuasiIso
    ((C.bidegShiftFunctor a b ⋙ F.restrictRightFunctor) ⋙ Q₀)
    ((F.restrictRightFunctor ⋙ C₀.bidegShiftFunctor a b) ⋙ Q₀)
    (C.derivedBidegShift a b ⋙ F.derivedRestrictRight)
    (F.derivedRestrictRight ⋙ C₀.derivedBidegShift a b)
    (Functor.isoWhiskerRight (F.restrictRightBidegShiftIso a b) Q₀)

/-- Derived induction along a dg functor commutes with derived bigraded shifts,
by uniqueness of left adjoints (X 4330–4332). -/
def DGCat.DGFunctor.derivedInduceRightBidegShiftIso (F : DGCat.DGFunctor C₀ C) (a b : ℤ) :
    C₀.derivedBidegShift a b ⋙ F.derivedInduceRight ≅
      F.derivedInduceRight ⋙ C.derivedBidegShift a b :=
  let adj₁ := (C₀.derivedBidegShiftEquiv a b).toAdjunction.comp F.derivedInduceRightAdjunction
  let adj₂ := F.derivedInduceRightAdjunction.comp (C.derivedBidegShiftEquiv a b).toAdjunction
  adj₁.leftAdjointUniq (adj₂.ofNatIsoRight (F.derivedRestrictRightBidegShiftIso (-a) (-b)))

/-- Derived induction sends a bigraded shift of a representable `u₀` to the
corresponding bigraded shift of `F.obj u₀` (X 4330–4343). -/
def DGCat.DGFunctor.derivedInduceRightBidegShiftedRepresentable (F : DGCat.DGFunctor C₀ C)
    (u₀ : C₀.Obj) (a b : ℤ) :
    F.derivedInduceRight.obj (C₀.bidegShiftedRepresentable u₀ a b) ≅
      C.bidegShiftedRepresentable (F.obj u₀) a b :=
  F.derivedInduceRight.mapIso ((C₀.derivedBidegShiftFac a b).app (C₀.coyoneda u₀)).symm ≪≫
    (F.derivedInduceRightBidegShiftIso a b).app (C₀.derivedRepresentable u₀) ≪≫
    (C.derivedBidegShift a b).mapIso (F.derivedInduceRightRepresentable u₀) ≪≫
    (C.derivedBidegShiftFac a b).app (C.coyoneda (F.obj u₀))

/-- By the derived induction–restriction adjunction and bigraded derived Yoneda,
morphisms from the induced bigraded shift `F_!(u₀[a]⟨b⟩)` to `one` are
canonically equivalent to `H^{-a, -b}(Hom_C(F(u₀), one))` (X 4330–4343, 4923–4929). -/
def DGCat.DGFunctor.derivedInduceBidegShiftHomEquiv (F : DGCat.DGFunctor C₀ C)
    (u₀ : C₀.Obj) (one : C.Obj) (a b : ℤ) :
    (F.derivedInduceRight.obj (C₀.bidegShiftedRepresentable u₀ a b) ⟶
      C.derivedRepresentable one) ≃
        ↥((C.Hom (F.obj u₀) one).Hdeg (-a) (-b)) :=
  ((F.derivedAdjointOnRepresentable one).app
    (Opposite.op (C₀.bidegShiftedRepresentable u₀ a b))).toEquiv.trans
      (C₀.derivedBidegShiftHomEquiv u₀ (F.restrictRight (C.coyoneda one)) a b)

/-- If `F(u₀) = one` and the scalar map `k → End_C(one)` is a quasi-isomorphism,
then for every nonzero perverse degree `n` and every weight `q`, the Hom space
from `F_!(u₀[-(n - 2q)]⟨-2q⟩)` to `one` vanishes by adjunction (X 4923–4929). -/
theorem DGCat.DGFunctor.derivedInduceBidegShift_vanishes (F : DGCat.DGFunctor C₀ C)
    {u₀ : C₀.Obj} {one : C.Obj} (hu : F.obj u₀ = one)
    (emptyId : (Gl2.Annular.emptyScalarMap (C.Hom one one) (C.id one) (C.id_deg one)
      (C.id_closed one)).QuasiIso)
    {n : ℤ} (hn : n ≠ 0) (q : ℤ) :
    Subsingleton (F.derivedInduceRight.obj
      (C₀.bidegShiftedRepresentable u₀ (-(n - 2 * q)) (-(2 * q))) ⟶
        C.derivedRepresentable one) := by
  have hδ : Subsingleton ↥((C.Hom one one).Hδ n) := ModuleCat.subsingleton_of_isZero
    ((Annular.ofModule_perverse_isZero (ModuleCat.of k k) hn).of_iso
      (Annular.perverseIso _ emptyId n).symm)
  have hdeg : Subsingleton ↥((C.Hom one one).Hdeg (n - 2 * q) (2 * q)) :=
    (Submodule.inclusion_injective ((C.Hom one one).Hdeg_le_Hδ (h := n - 2 * q) (q := 2 * q)
      (n := n) (by omega))).subsingleton
  have hdeg' : Subsingleton ↥((C.Hom (F.obj u₀) one).Hdeg (-(-(n - 2 * q))) (-(-(2 * q)))) := by
    rw [hu, neg_neg, neg_neg]
    exact hdeg
  exact (F.derivedInduceBidegShiftHomEquiv u₀ one (-(n - 2 * q)) (-(2 * q))).injective.subsingleton

end DGAdjunction

namespace Annular

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

section ShiftsAndTwists

variable {k : Type} [Field k] (B : GradedArcCoordinates k)

/-- Cohomological shift preserves the bounded finite-cohomology subcategory
`B.Compact` (X 4325–4353). -/
theorem GradedArcCoordinates.boundedFinite_shift (X : DerivedCategory B.Rep)
    (hX : B.boundedFinite X) (n : ℤ) : B.boundedFinite (X⟦n⟧) := by
  obtain ⟨⟨lo, hi, hlo, hhi⟩, hfin⟩ := hX
  refine ⟨⟨lo - n, hi - n,
    DerivedCategory.TStructure.t.isGE_shift X lo n (lo - n) (by omega),
    DerivedCategory.TStructure.t.isLE_shift X hi n (hi - n) (by omega)⟩, fun m => ?_⟩
  let e : (DerivedCategory.homologyFunctor B.Rep m).obj (X⟦n⟧) ≅
      (DerivedCategory.homologyFunctor B.Rep (m + n)).obj X :=
    ((DerivedCategory.homologyFunctor B.Rep 0).shiftIso n m (m + n) (add_comm n m)).app X
  have : Module.Finite k ((forget₂ B.Rep (ModuleCat k)).obj
      ((DerivedCategory.homologyFunctor B.Rep (m + n)).obj X)) := hfin (m + n)
  exact Module.Finite.equiv ((forget₂ B.Rep (ModuleCat k)).mapIso e).symm.toLinearEquiv

/-- Cohomological shift by `n` restricted to `B.Compact`. -/
def GradedArcCoordinates.shiftCompact (n : ℤ) : B.Compact ⥤ B.Compact :=
  ObjectProperty.lift B.boundedFinite
    (ObjectProperty.ι B.boundedFinite ⋙ shiftFunctor (DerivedCategory B.Rep) n)
    (fun X => B.boundedFinite_shift X.obj X.property n)

/-- Zero shift on `B.Compact` is naturally isomorphic to the identity. -/
def GradedArcCoordinates.shiftCompactZeroIso : B.shiftCompact 0 ≅ 𝟭 B.Compact :=
  NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ ((shiftFunctorZero (DerivedCategory B.Rep) ℤ).app X.obj))
    (fun f => by
      ext
      exact (shiftFunctorZero (DerivedCategory B.Rep) ℤ).hom.naturality f.hom)

/-- Composition of cohomological shifts on `B.Compact`. -/
def GradedArcCoordinates.shiftCompactAddIso (m n : ℤ) :
    B.shiftCompact m ⋙ B.shiftCompact n ≅ B.shiftCompact (m + n) :=
  NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _
      ((shiftFunctorAdd' (DerivedCategory B.Rep) m n (m + n) rfl).app X.obj).symm)
    (fun f => by
      ext
      exact (shiftFunctorAdd' (DerivedCategory B.Rep) m n (m + n) rfl).inv.naturality f.hom)

/-- Twist a right comodule over a bialgebra by a group-like element `g`,
keeping the underlying vector space unchanged and multiplying the coaction on
the right by `g` (X 3868–3888). -/
@[instance_reducible]
def twistComoduleStruct {H M : Type} [Ring H] [Bialgebra k H]
    [AddCommGroup M] [Module k M] (inst : Comodule k H M) (g : GroupLike k H) :
    Comodule k H M where
  coact := (LinearMap.mulRight k g.val).lTensor M ∘ₗ inst.coact
  coassoc := by
    have hcomul : Coalgebra.comul ∘ₗ LinearMap.mulRight k g.val =
        TensorProduct.map (LinearMap.mulRight k g.val) (LinearMap.mulRight k g.val) ∘ₗ
          Coalgebra.comul (R := k) (A := H) := by
      ext h
      change Coalgebra.comul (R := k) (h * g.val) =
        TensorProduct.map (LinearMap.mulRight k g.val) (LinearMap.mulRight k g.val)
          (Coalgebra.comul (R := k) h)
      rw [Bialgebra.comul_mul, g.isGroupLikeElem_val.comul_eq_tmul_self]
      refine TensorProduct.inductionOn (Coalgebra.comul (R := k) h)
        (fun a b => by simp [Algebra.TensorProduct.tmul_mul_tmul])
        (fun x y hx hy => by simp [add_mul, map_add, hx, hy])
    have hlhs : (TensorProduct.assoc k M H H).toLinearMap ∘ₗ
        (((LinearMap.mulRight k g.val).lTensor M ∘ₗ inst.coact).rTensor H) ∘ₗ
          ((LinearMap.mulRight k g.val).lTensor M ∘ₗ inst.coact) =
        (TensorProduct.map (LinearMap.mulRight k g.val) (LinearMap.mulRight k g.val)).lTensor M ∘ₗ
          (TensorProduct.assoc k M H H).toLinearMap ∘ₗ (inst.coact.rTensor H ∘ₗ inst.coact) := by
      ext m
      change (TensorProduct.assoc k M H H)
        ((((LinearMap.mulRight k g.val).lTensor M ∘ₗ inst.coact).rTensor H)
          ((LinearMap.mulRight k g.val).lTensor M (inst.coact m))) =
        ((TensorProduct.map (LinearMap.mulRight k g.val) (LinearMap.mulRight k g.val)).lTensor M)
          ((TensorProduct.assoc k M H H)
            ((inst.coact.rTensor H) (inst.coact m)))
      refine TensorProduct.inductionOn (inst.coact m)
        (fun m' h => by
          simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
          refine TensorProduct.inductionOn (inst.coact m')
            (fun m'' h' => by simp)
            (fun x y hx hy => by
              rw [map_add, TensorProduct.add_tmul, map_add,
                TensorProduct.add_tmul, map_add, map_add, hx, hy]))
        (fun x y hx hy => by simp [map_add, hx, hy])
    rw [hlhs, inst.coassoc, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, hcomul]
  lTensor_counit_comp_coact := by
    have hcounit : Coalgebra.counit (R := k) ∘ₗ LinearMap.mulRight k g.val =
        Coalgebra.counit (R := k) := by
      ext h
      change Coalgebra.counit (R := k) (h * g.val) = Coalgebra.counit (R := k) h
      rw [Bialgebra.counit_mul, g.isGroupLikeElem_val.counit_eq_one, mul_one]
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, hcounit,
      inst.lTensor_counit_comp_coact]

/-- Helper constructing the twisted `ComoduleCat` object without shadowing
`M.instComodule`. -/
abbrev twistComoduleObj {H : Type} [Ring H] [Bialgebra k H] (g : GroupLike k H)
    {M : Type} [AddCommGroup M] [Module k M] (inst : Comodule k H M) :
    ComoduleCat.{0, 0, 0} k H :=
  letI : Comodule k H M := twistComoduleStruct inst g
  ComoduleCat.of k H M

/-- Twisting a `B.Rep` comodule by the weight-`q` rotation character
`B.vacuumCharacter q` (X 3868–3888, 4345–4353). -/
def GradedArcCoordinates.characterTwistRep (q : ℤ) : B.Rep ⥤ B.Rep where
  obj M := twistComoduleObj (B.vacuumCharacter q) M.instComodule
  map {M N} f :=
    { toLinearMap := f.toLinearMap
      map_coact := by
        change TensorProduct.map f.toLinearMap LinearMap.id ∘ₗ
            ((LinearMap.mulRight k (B.vacuumCharacter q).val).lTensor M ∘ₗ M.instComodule.coact) =
          ((LinearMap.mulRight k (B.vacuumCharacter q).val).lTensor N ∘ₗ N.instComodule.coact) ∘ₗ
            f.toLinearMap
        rw [LinearMap.comp_assoc, ← f.map_coact, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
        congr 1
        ext m h
        simp }
  map_id _ := ComoduleCat.hom_ext k B.coordinate fun _ => rfl
  map_comp _ _ := ComoduleCat.hom_ext k B.coordinate fun _ => rfl

instance (q : ℤ) : (B.characterTwistRep q).Additive where
  map_add := by
    intro M N f g
    exact ComoduleCat.hom_ext k B.coordinate fun _ => rfl

private theorem characterTwistRep_exact (q : ℤ) :
    PreservesFiniteLimits (B.characterTwistRep q) ∧
      PreservesFiniteColimits (B.characterTwistRep q) :=
  ((Functor.exact_tfae (B.characterTwistRep q)).out 2 4).mp fun (S : ShortComplex B.Rep) h =>
    (S.map (B.characterTwistRep q)).comoduleCat_exact_iff_function_exact.mpr
      (S.comoduleCat_exact_iff_function_exact.mp h)

instance (q : ℤ) : PreservesFiniteLimits (B.characterTwistRep q) :=
  (characterTwistRep_exact B q).1

instance (q : ℤ) : PreservesFiniteColimits (B.characterTwistRep q) :=
  (characterTwistRep_exact B q).2

/-- Twisting by rotation weight `0` is naturally isomorphic to the identity on `B.Rep`. -/
def GradedArcCoordinates.characterTwistRepZeroIso : B.characterTwistRep 0 ≅ 𝟭 B.Rep :=
  NatIso.ofComponents
    (fun M =>
      have h1 : (B.vacuumCharacter 0).val = 1 := by
        rw [vacuumCharacter, BialgHom.val_mapGroupLike, zpow_zero, GroupLike.val_one, map_one]
      { hom :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext m
              simp only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
              change (LinearMap.mulRight k (B.vacuumCharacter 0).val).lTensor M
                  (M.instComodule.coact m) = M.instComodule.coact m
              rw [h1]
              refine TensorProduct.inductionOn (M.instComodule.coact m)
                (fun m' h => by simp) (fun x y hx hy => by rw [map_add, hx, hy]) }
        inv :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext m
              simp only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
              change M.instComodule.coact m =
                (LinearMap.mulRight k (B.vacuumCharacter 0).val).lTensor M (M.instComodule.coact m)
              rw [h1]
              refine TensorProduct.inductionOn (M.instComodule.coact m)
                (fun m' h => by simp) (fun x y hx hy => by rw [map_add, ← hx, ← hy]) }
        hom_inv_id := ComoduleCat.hom_ext k B.coordinate fun _ => rfl
        inv_hom_id := ComoduleCat.hom_ext k B.coordinate fun _ => rfl })
    (fun _ => ComoduleCat.hom_ext k B.coordinate fun _ => rfl)

/-- Successive rotation-character twists add their weights on `B.Rep`. -/
def GradedArcCoordinates.characterTwistRepAddIso (q r : ℤ) :
    B.characterTwistRep q ⋙ B.characterTwistRep r ≅ B.characterTwistRep (q + r) :=
  NatIso.ofComponents
    (fun M =>
      have hmul : (B.vacuumCharacter q).val * (B.vacuumCharacter r).val =
          (B.vacuumCharacter (q + r)).val := by
        rw [vacuumCharacter, vacuumCharacter, vacuumCharacter,
          BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike,
          ← map_mul, ← GroupLike.val_mul, ← zpow_add]
      { hom :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext m
              simp only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
              change (LinearMap.mulRight k (B.vacuumCharacter r).val).lTensor M
                  ((LinearMap.mulRight k (B.vacuumCharacter q).val).lTensor M
                    (M.instComodule.coact m)) =
                (LinearMap.mulRight k (B.vacuumCharacter (q + r)).val).lTensor M
                  (M.instComodule.coact m)
              refine TensorProduct.inductionOn (M.instComodule.coact m)
                (fun m' h => by simp [mul_assoc, hmul])
                (fun x y hx hy => by simp [map_add, hx, hy]) }
        inv :=
          { toLinearMap := LinearMap.id
            map_coact := by
              ext m
              simp only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
              change (LinearMap.mulRight k (B.vacuumCharacter (q + r)).val).lTensor M
                  (M.instComodule.coact m) =
                (LinearMap.mulRight k (B.vacuumCharacter r).val).lTensor M
                  ((LinearMap.mulRight k (B.vacuumCharacter q).val).lTensor M
                    (M.instComodule.coact m))
              refine TensorProduct.inductionOn (M.instComodule.coact m)
                (fun m' h => by simp [mul_assoc, hmul])
                (fun x y hx hy => by simp [map_add, hx, hy]) }
        hom_inv_id := ComoduleCat.hom_ext k B.coordinate fun _ => rfl
        inv_hom_id := ComoduleCat.hom_ext k B.coordinate fun _ => rfl })
    (fun _ => ComoduleCat.hom_ext k B.coordinate fun _ => rfl)

/-- The trivial one-dimensional representation in `B.Rep`. -/
abbrev GradedArcCoordinates.trivialRep : B.Rep :=
  letI : Comodule k B.coordinate k := Comodule.trivial
  ComoduleCat.of k B.coordinate k

/-- Twisting the trivial comodule by weight `q` produces `B.characterLine q`. -/
def GradedArcCoordinates.characterTwistRepTrivialIso (q : ℤ) :
    (B.characterTwistRep q).obj B.trivialRep ≅ B.characterLine q :=
  ComoduleCat.isoOfLinearEquiv k _ (LinearEquiv.refl k k) (by
    apply LinearMap.ext_ring
    change TensorProduct.map LinearMap.id LinearMap.id
        ((LinearMap.mulRight k (B.vacuumCharacter q).val).lTensor k
          ((1 : k) ⊗ₜ[k] (1 : B.coordinate))) =
      (1 : k) ⊗ₜ[k] (B.vacuumCharacter q).val
    simp)

/-- Derived rotation-character twist of weight `q` on `DerivedCategory B.Rep`. -/
abbrev GradedArcCoordinates.characterTwist (q : ℤ) :=
  (B.characterTwistRep q).mapDerivedCategory

/-- Rotation-character twist preserves `B.Compact`. -/
theorem GradedArcCoordinates.boundedFinite_characterTwist (q : ℤ)
    (X : DerivedCategory B.Rep) (hX : B.boundedFinite X) :
    B.boundedFinite ((B.characterTwist q).obj X) := by
  obtain ⟨⟨lo, hi, hlo, hhi⟩, hfin⟩ := hX
  have hge : ((B.characterTwist q).obj X).IsGE lo :=
    (isGE_iff _ _).mpr fun n hn =>
      ((B.characterTwistRep q).map_isZero ((isGE_iff _ _).mp hlo n hn)).of_iso
        (((B.characterTwistRep q).mapDerivedCategoryCompHomologyFunctorIso n).app X)
  have hle : ((B.characterTwist q).obj X).IsLE hi :=
    (isLE_iff _ _).mpr fun n hn =>
      ((B.characterTwistRep q).map_isZero ((isLE_iff _ _).mp hhi n hn)).of_iso
        (((B.characterTwistRep q).mapDerivedCategoryCompHomologyFunctorIso n).app X)
  refine ⟨⟨lo, hi, hge, hle⟩, fun n => ?_⟩
  let e := ((B.characterTwistRep q).mapDerivedCategoryCompHomologyFunctorIso n).app X
  have : Module.Finite k ((forget₂ B.Rep (ModuleCat k)).obj
      ((DerivedCategory.homologyFunctor B.Rep n ⋙ B.characterTwistRep q).obj X)) := hfin n
  exact Module.Finite.equiv ((forget₂ B.Rep (ModuleCat k)).mapIso e).symm.toLinearEquiv

/-- Rotation-character twist of weight `q` restricted to `B.Compact`. -/
def GradedArcCoordinates.twistCompact (q : ℤ) : B.Compact ⥤ B.Compact :=
  ObjectProperty.lift B.boundedFinite
    (ObjectProperty.ι B.boundedFinite ⋙ B.characterTwist q)
    (fun X => B.boundedFinite_characterTwist q X.obj X.property)

/-- Weight-zero twist on `B.Compact` is naturally isomorphic to the identity. -/
def GradedArcCoordinates.twistCompactZeroIso : B.twistCompact 0 ≅ 𝟭 B.Compact := by
  let Q := DerivedCategory.Q (C := B.Rep)
  let W := HomologicalComplex.quasiIso B.Rep (.up ℤ)
  let hId : (𝟭 B.Rep).mapHomologicalComplex (.up ℤ) ≅ 𝟭 (CochainComplex B.Rep ℤ) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext; rfl)
  let e : B.characterTwist 0 ≅ 𝟭 (DerivedCategory B.Rep) :=
    Localization.liftNatIso Q W
      ((B.characterTwistRep 0).mapHomologicalComplex (.up ℤ) ⋙ Q)
      (Q ⋙ 𝟭 (DerivedCategory B.Rep))
      (B.characterTwist 0) (𝟭 (DerivedCategory B.Rep))
      (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex B.characterTwistRepZeroIso (.up ℤ)) Q
        ≪≫ Functor.isoWhiskerRight hId Q ≪≫ Functor.leftUnitor Q ≪≫ (Functor.rightUnitor Q).symm)
  exact NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ (e.app X.obj))
    (fun f => by ext; exact e.hom.naturality f.hom)

/-- Composition of rotation-character twists on `B.Compact`. -/
def GradedArcCoordinates.twistCompactAddIso (q r : ℤ) :
    B.twistCompact q ⋙ B.twistCompact r ≅ B.twistCompact (q + r) := by
  let Q := DerivedCategory.Q (C := B.Rep)
  let W := HomologicalComplex.quasiIso B.Rep (.up ℤ)
  let F := B.characterTwistRep q
  let G := B.characterTwistRep r
  let hComp : (F ⋙ G).mapHomologicalComplex (.up ℤ) ≅
      F.mapHomologicalComplex (.up ℤ) ⋙ G.mapHomologicalComplex (.up ℤ) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext; rfl)
  letI : Localization.Lifting Q W
      ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ Q) (B.characterTwist q ⋙ B.characterTwist r) :=
    ⟨(Functor.associator Q F.mapDerivedCategory G.mapDerivedCategory).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors G.mapDerivedCategory ≪≫
      Functor.associator (F.mapHomologicalComplex (.up ℤ)) Q G.mapDerivedCategory ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ Q).symm ≪≫
      Functor.isoWhiskerRight hComp.symm Q⟩
  let e : B.characterTwist q ⋙ B.characterTwist r ≅ B.characterTwist (q + r) :=
    Localization.liftNatIso Q W
      ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ Q)
      ((B.characterTwistRep (q + r)).mapHomologicalComplex (.up ℤ) ⋙ Q)
      (B.characterTwist q ⋙ B.characterTwist r) (B.characterTwist (q + r))
      (Functor.isoWhiskerRight
        (NatIso.mapHomologicalComplex (B.characterTwistRepAddIso q r) (.up ℤ)) Q)
  exact NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ (e.app X.obj))
    (fun f => by ext; exact e.hom.naturality f.hom)

/-- Every compact rotation-character lift `B.vacuumLift n q` is canonically
isomorphic to shifting the weight-`q` twist of `B.unit` by `-n` (X 4345–4353). -/
def GradedArcCoordinates.vacuumLiftIsoShiftTwist (n q : ℤ) (hu : B.boundedFinite B.unit) :
    (B.shiftCompact (-n)).obj ((B.twistCompact q).obj ⟨B.unit, hu⟩) ≅ B.vacuumLift n q :=
  let eTwist : (B.characterTwist q).obj B.unit ≅
      (singleFunctor B.Rep 0).obj (B.characterLine q) :=
    ((B.characterTwistRep q).mapDerivedCategorySingleFunctor 0).app B.trivialRep ≪≫
      (singleFunctor B.Rep 0).mapIso (B.characterTwistRepTrivialIso q)
  ObjectProperty.isoMk _
    ((shiftFunctor (DerivedCategory B.Rep) (-n)).mapIso eTwist ≪≫
      ((singleFunctors B.Rep).shiftIso (-n) n 0 (by omega)).app (B.characterLine q))

end ShiftsAndTwists

section GradedRealization

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj}

/-- Compatibility of a `DefectRealization` with the two grading generators on
`D.coordinates.Compact`: cohomological shift `[1]` maps to `(1, 0)` bigraded
shift, and the weight-`1` rotation twist maps to the even internal shift
`(2, -2)` (X 3868–3871, 4325–4329). -/
structure GradedRealizationCompat (D : DefectRealization C one) where
  /-- Cohomological shift `[1]` intertwines with `derivedBidegShift 1 0`. -/
  shiftOne : D.coordinates.shiftCompact 1 ⋙ D.L ≅ D.L ⋙ C.derivedBidegShift 1 0
  /-- Weight-`1` rotation twist intertwines with `derivedBidegShift 2 (-2)`. -/
  twistOne : D.coordinates.twistCompact 1 ⋙ D.L ≅ D.L ⋙ C.derivedBidegShift 2 (-2)

namespace GradedRealizationCompat

variable {D : DefectRealization C one} (G : GradedRealizationCompat D)

/-- Invert `shiftOne` to obtain the shift-by-`-1` intertwining isomorphism. -/
def shiftNegOne :
    D.coordinates.shiftCompact (-1) ⋙ D.L ≅ D.L ⋙ C.derivedBidegShift (-1) 0 := by
  let S := D.coordinates.shiftCompact
  let E := C.derivedBidegShift
  have hS : S (-1) ⋙ S 1 ≅ 𝟭 D.coordinates.Compact :=
    D.coordinates.shiftCompactAddIso (-1) 1 ≪≫
      eqToIso (by rw [neg_add_cancel]) ≪≫ D.coordinates.shiftCompactZeroIso
  have hE : E 1 0 ⋙ E (-1) 0 ≅ 𝟭 C.DerivedRightModules :=
    C.derivedBidegShiftCompIso 1 0 (-1) 0 ≪≫
      eqToIso (by rw [add_neg_cancel, add_zero]) ≪≫ C.derivedBidegShiftZeroIso
  exact (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft (S (-1) ⋙ D.L) hE.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.associator (S (-1)) D.L (E 1 0) ≪≫
        Functor.isoWhiskerLeft (S (-1)) G.shiftOne.symm ≪≫
        (Functor.associator (S (-1)) (S 1) D.L).symm ≪≫
        Functor.isoWhiskerRight hS D.L ≪≫
        Functor.leftUnitor D.L)
      (E (-1) 0)

/-- Invert `twistOne` to obtain the weight-`-1` intertwining isomorphism. -/
def twistNegOne :
    D.coordinates.twistCompact (-1) ⋙ D.L ≅ D.L ⋙ C.derivedBidegShift (-2) 2 := by
  let T := D.coordinates.twistCompact
  let E := C.derivedBidegShift
  have hT : T (-1) ⋙ T 1 ≅ 𝟭 D.coordinates.Compact :=
    D.coordinates.twistCompactAddIso (-1) 1 ≪≫
      eqToIso (by rw [neg_add_cancel]) ≪≫ D.coordinates.twistCompactZeroIso
  have hE : E 2 (-2) ⋙ E (-2) 2 ≅ 𝟭 C.DerivedRightModules :=
    C.derivedBidegShiftCompIso 2 (-2) (-2) 2 ≪≫
      eqToIso (by rw [add_neg_cancel, neg_add_cancel]) ≪≫ C.derivedBidegShiftZeroIso
  exact (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft (T (-1) ⋙ D.L) hE.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.associator (T (-1)) D.L (E 2 (-2)) ≪≫
        Functor.isoWhiskerLeft (T (-1)) G.twistOne.symm ≪≫
        (Functor.associator (T (-1)) (T 1) D.L).symm ≪≫
        Functor.isoWhiskerRight hT D.L ≪≫
        Functor.leftUnitor D.L)
      (E (-2) 2)

/-- `D.L` intertwines every nonnegative cohomological shift `m : ℕ` with
`C.derivedBidegShift m 0`. -/
def shiftIsoNat : ∀ m : ℕ,
    D.coordinates.shiftCompact (m : ℤ) ⋙ D.L ≅ D.L ⋙ C.derivedBidegShift (m : ℤ) 0
  | 0 =>
      Functor.isoWhiskerRight D.coordinates.shiftCompactZeroIso D.L ≪≫
        Functor.leftUnitor D.L ≪≫ (Functor.rightUnitor D.L).symm ≪≫
        Functor.isoWhiskerLeft D.L C.derivedBidegShiftZeroIso.symm
  | m + 1 =>
      Functor.isoWhiskerRight
        (eqToIso (by push_cast; rfl) ≪≫ (D.coordinates.shiftCompactAddIso m 1).symm) D.L ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ G.shiftOne ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (shiftIsoNat m) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft D.L
          (C.derivedBidegShiftCompIso m 0 1 0 ≪≫ eqToIso (by push_cast; simp))

/-- `D.L` intertwines every negative cohomological shift `-(m : ℤ)` with
`C.derivedBidegShift (-(m : ℤ)) 0`. -/
def shiftIsoNegNat : ∀ m : ℕ,
    D.coordinates.shiftCompact (-(m : ℤ)) ⋙ D.L ≅ D.L ⋙ C.derivedBidegShift (-(m : ℤ)) 0
  | 0 =>
      Functor.isoWhiskerRight
        (eqToIso (by simp) ≪≫ D.coordinates.shiftCompactZeroIso) D.L ≪≫
        Functor.leftUnitor D.L ≪≫ (Functor.rightUnitor D.L).symm ≪≫
        Functor.isoWhiskerLeft D.L (C.derivedBidegShiftZeroIso.symm ≪≫ eqToIso (by simp))
  | m + 1 =>
      Functor.isoWhiskerRight
        (eqToIso (by push_cast; rw [neg_add]) ≪≫
          (D.coordinates.shiftCompactAddIso (-(m : ℤ)) (-1)).symm) D.L ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ G.shiftNegOne ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (shiftIsoNegNat m) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft D.L
          (C.derivedBidegShiftCompIso (-(m : ℤ)) 0 (-1) 0 ≪≫
            eqToIso (by congr 1; omega))

/-- `D.L` intertwines every integer cohomological shift `n` with
`C.derivedBidegShift n 0` (X 4325–4329). -/
def shiftIso : ∀ n : ℤ,
    D.coordinates.shiftCompact n ⋙ D.L ≅ D.L ⋙ C.derivedBidegShift n 0
  | Int.ofNat m => G.shiftIsoNat m
  | Int.negSucc m =>
      Functor.isoWhiskerRight
        (eqToIso (by rw [Int.negSucc_eq, Nat.cast_add, Nat.cast_one])) D.L ≪≫
        G.shiftIsoNegNat (m + 1) ≪≫
        Functor.isoWhiskerLeft D.L
          (eqToIso (by rw [Int.negSucc_eq, Nat.cast_add, Nat.cast_one]))

/-- `D.L` intertwines every nonnegative rotation-character twist `m : ℕ` with
`C.derivedBidegShift (2 * m) (-2 * m)`. -/
def twistIsoNat : ∀ m : ℕ,
    D.coordinates.twistCompact (m : ℤ) ⋙ D.L ≅
      D.L ⋙ C.derivedBidegShift (2 * (m : ℤ)) (-2 * (m : ℤ))
  | 0 =>
      Functor.isoWhiskerRight D.coordinates.twistCompactZeroIso D.L ≪≫
        Functor.leftUnitor D.L ≪≫ (Functor.rightUnitor D.L).symm ≪≫
        Functor.isoWhiskerLeft D.L (C.derivedBidegShiftZeroIso.symm ≪≫ eqToIso (by simp))
  | m + 1 =>
      Functor.isoWhiskerRight
        (eqToIso (by push_cast; rfl) ≪≫ (D.coordinates.twistCompactAddIso m 1).symm) D.L ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ G.twistOne ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (twistIsoNat m) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft D.L
          (C.derivedBidegShiftCompIso (2 * (m : ℤ)) (-2 * (m : ℤ)) 2 (-2) ≪≫
            eqToIso (by congr 1; push_cast; ring))

/-- `D.L` intertwines every negative rotation-character twist `-(m : ℤ)` with
`C.derivedBidegShift (2 * -(m : ℤ)) (-2 * -(m : ℤ))`. -/
def twistIsoNegNat : ∀ m : ℕ,
    D.coordinates.twistCompact (-(m : ℤ)) ⋙ D.L ≅
      D.L ⋙ C.derivedBidegShift (2 * -(m : ℤ)) (-2 * -(m : ℤ))
  | 0 =>
      Functor.isoWhiskerRight
        (eqToIso (by simp) ≪≫ D.coordinates.twistCompactZeroIso) D.L ≪≫
        Functor.leftUnitor D.L ≪≫ (Functor.rightUnitor D.L).symm ≪≫
        Functor.isoWhiskerLeft D.L (C.derivedBidegShiftZeroIso.symm ≪≫ eqToIso (by simp))
  | m + 1 =>
      Functor.isoWhiskerRight
        (eqToIso (by push_cast; rw [neg_add]) ≪≫
          (D.coordinates.twistCompactAddIso (-(m : ℤ)) (-1)).symm) D.L ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ G.twistNegOne ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (twistIsoNegNat m) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft D.L
          (C.derivedBidegShiftCompIso (2 * -(m : ℤ)) (-2 * -(m : ℤ)) (-2) 2 ≪≫
            eqToIso (by congr 1 <;> (push_cast; ring)))

/-- `D.L` intertwines every integer rotation-character twist `q` with
`C.derivedBidegShift (2 * q) (-2 * q)` (X 3868–3871, 4325–4329). -/
def twistIso : ∀ q : ℤ,
    D.coordinates.twistCompact q ⋙ D.L ≅ D.L ⋙ C.derivedBidegShift (2 * q) (-2 * q)
  | Int.ofNat m => G.twistIsoNat m
  | Int.negSucc m =>
      Functor.isoWhiskerRight
        (eqToIso (by rw [Int.negSucc_eq, Nat.cast_add, Nat.cast_one])) D.L ≪≫
        G.twistIsoNegNat (m + 1) ≪≫
        Functor.isoWhiskerLeft D.L
          (eqToIso (by rw [Int.negSucc_eq, Nat.cast_add, Nat.cast_one]))

/-- For every perverse degree `n` and rotation weight `q`, `D.L` maps
`vacuumLift n q` to the bigraded shift `one[-(n - 2q)]⟨-2q⟩` of the annular
unit (X 4325–4353, 4923–4929). -/
def vacuumLiftIso (n q : ℤ) :
    D.L.obj (D.coordinates.vacuumLift n q) ≅
      C.bidegShiftedRepresentable one (-(n - 2 * q)) (-(2 * q)) :=
  D.L.mapIso (D.coordinates.vacuumLiftIsoShiftTwist n q D.unit_compact).symm ≪≫
    (G.shiftIso (-n)).app
      ((D.coordinates.twistCompact q).obj ⟨D.coordinates.unit, D.unit_compact⟩) ≪≫
    (C.derivedBidegShift (-n) 0).mapIso
      ((G.twistIso q).app ⟨D.coordinates.unit, D.unit_compact⟩) ≪≫
    (C.derivedBidegShift (-n) 0).mapIso ((C.derivedBidegShift (2 * q) (-2 * q)).mapIso D.unitIso) ≪≫
    (C.derivedBidegShiftCompIso (2 * q) (-2 * q) (-n) 0).app (C.derivedRepresentable one) ≪≫
    (eqToIso (by congr 1 <;> ring)).app (C.derivedRepresentable one) ≪≫
    (C.derivedBidegShiftFac (-(n - 2 * q)) (-(2 * q))).app (C.coyoneda one)

/-- By adjunction, morphisms from `vacuumLift n q` to `D.defect` are
canonically equivalent to `H^{n - 2q, 2q}(End(one))` (X 4923–4929). -/
def vacuumLiftHomEquiv (n q : ℤ) :
    ((D.coordinates.vacuumLift n q).obj ⟶ D.defect) ≃
      ↥((C.Hom one one).Hdeg (n - 2 * q) (2 * q)) :=
  ((D.adjunctionOnUnit.app (Opposite.op (D.coordinates.vacuumLift n q))).toEquiv.symm).trans
    (D.bidegShiftHomEquiv (D.coordinates.vacuumLift n q) (n - 2 * q) (2 * q)
      (G.vacuumLiftIso n q))

/-- If `D.L` factors as a grading-compatible functor
`E : D.coordinates.Compact ⥤ C₀.DerivedRightModules` followed by derived
induction `F.derivedInduceRight` along a dg functor `F : DGFunctor C₀ C`,
then `D` inherits `GradedRealizationCompat D` from
`F.derivedInduceRightBidegShiftIso` (X 4325–4332, 4923–4929). -/
def ofDGInduction {C₀ : DGCat k} (F : DGCat.DGFunctor C₀ C)
    (E : D.coordinates.Compact ⥤ C₀.DerivedRightModules)
    (factor : D.L ≅ E ⋙ F.derivedInduceRight)
    (shiftE : D.coordinates.shiftCompact 1 ⋙ E ≅ E ⋙ C₀.derivedBidegShift 1 0)
    (twistE : D.coordinates.twistCompact 1 ⋙ E ≅ E ⋙ C₀.derivedBidegShift 2 (-2)) :
    GradedRealizationCompat D where
  shiftOne :=
    Functor.isoWhiskerLeft (D.coordinates.shiftCompact 1) factor ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight shiftE F.derivedInduceRight ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft E (F.derivedInduceRightBidegShiftIso 1 0) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight factor.symm (C.derivedBidegShift 1 0)
  twistOne :=
    Functor.isoWhiskerLeft (D.coordinates.twistCompact 1) factor ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight twistE F.derivedInduceRight ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft E (F.derivedInduceRightBidegShiftIso 2 (-2)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight factor.symm (C.derivedBidegShift 2 (-2))

end GradedRealizationCompat

end GradedRealization

end Annular

end ExoticS4
