/- Integral cup and cap Hom coordinates (F l.1206–1211, 1233–1247). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.IntegralHom
public import ExoticS4.Lib.Gl2.Tangle.MatchingSpanning

/-! Circle splitting in the degree where the complementary Hom vanishes. -/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.FoamCat
open CategoryTheory Equiv
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

set_option backward.isDefEq.respectTransparency false

/-- The negative-degree part of a matching endomorphism lattice vanishes. -/
theorem matching_negative_zero {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) {n m : ℤ} (h : m < n)
    (f : MatchingModel.obj P a n ⟶ MatchingModel.obj P a m) : f = 0 := by
  let e := MatchingModel.arcFoamEquiv P a a (m - n)
  have hbot : MatchingModel.arcDegree P a a (m - n) = ⊥ := by
    rw [← MatchingModel.closedDegree_eq_arcDegree, inv_mul_cancel, Pigments.closedDegree,
      iSup_eq_bot]
    exact fun i => ite_eq_right (by
      simpa only [TauCeti.orbitCount_one, Nat.card_eq_fintype_card] using
        (show ¬ -(Fintype.card E : ℤ) + (m - n) = -(Fintype.card E : ℤ) + 2 * i
          from by omega))
  have hzero : e.symm f = 0 :=
    Subtype.ext ((Submodule.mem_bot k).mp (hbot ▸ (e.symm f).property))
  exact e.symm.injective (hzero.trans (map_zero e.symm).symm)

/-- When the off-diagonal negative-degree component vanishes, circle splitting
identifies an undotted cup Hom with the upper endomorphism summand. -/
def circleCupToEnd (X : FoamCat P k C)
    (hzero : ∀ f : X.shiftBy 1 ⟶ X.shiftBy (-1), f = 0) :
    (X.shiftBy 1 ⟶ X.circleObject) ≃ₗ[k] (X.shiftBy 1 ⟶ X.shiftBy 1) where
  toFun f := f ≫ X.circleDotCap
  invFun f := f ≫ X.circleCup
  left_inv f := by
    simpa only [Preadditive.comp_add, ← Category.assoc, hzero (f ≫ X.circleCap),
      Limits.zero_comp, add_zero, Category.comp_id] using
      congrArg (f ≫ ·) (circle_resolution X)
  right_inv f := by simp only [Category.assoc, circleCup_dotCap, Category.comp_id]
  map_add' f g := Preadditive.add_comp _ _ _ f g _
  map_smul' a f := Linear.smul_comp _ _ _ a f _

/-- The matching cap Hom is the lower endomorphism summand under the same
negative-degree vanishing. -/
def circleCapToEnd (X : FoamCat P k C)
    (hzero : ∀ f : X.shiftBy 1 ⟶ X.shiftBy (-1), f = 0) :
    (X.circleObject ⟶ X.shiftBy (-1)) ≃ₗ[k] (X.shiftBy (-1) ⟶ X.shiftBy (-1)) where
  toFun f := X.circleDotCup ≫ f
  invFun f := X.circleCap ≫ f
  left_inv f := by
    simpa only [Preadditive.add_comp, Category.assoc, hzero (X.circleCup ≫ f),
      Limits.comp_zero, zero_add, Category.id_comp] using
      congrArg (· ≫ f) (circle_resolution X)
  right_inv f := by simp only [← Category.assoc, circleDotCup_cap, Category.id_comp]
  map_add' f g := Preadditive.comp_add _ _ _ _ f g
  map_smul' a f := Linear.comp_smul _ _ _ _ a f

/-- The integral cup line over a matching, with its original quantum shift. -/
def matchingCircleCupHomEquiv {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    let X := MatchingModel.obj P a q
    (X.shiftBy 1 ⟶ X.circleObject) ≃ₗ[k] k :=
  (circleCupToEnd (MatchingModel.obj P a q)
    (matching_negative_zero a (show q + (-1) < q + 1 from by omega))).trans
    (matchingHomEquiv a (q + 1) hinj)

/-- The integral cap line over the same matching. -/
def matchingCircleCapHomEquiv {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    let X := MatchingModel.obj P a q
    (X.circleObject ⟶ X.shiftBy (-1)) ≃ₗ[k] k :=
  (circleCapToEnd (MatchingModel.obj P a q)
    (matching_negative_zero a (show q + (-1) < q + 1 from by omega))).trans
    (matchingHomEquiv a (q + (-1)) hinj)

/-- The positive basis vector of the cup line is the actual undotted cup. -/
theorem matchingCircleCupHomEquiv_symm_one {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    (matchingCircleCupHomEquiv a q hinj).symm 1 = (MatchingModel.obj P a q).circleCup := by
  change (identityHomEquiv _ (matching_scalar a (q + 1)) hinj).symm 1 ≫ _ = _
  rw [identityHomEquiv_symm_one, Category.id_comp]

/-- The positive basis vector of the cap line is the actual undotted cap. -/
theorem matchingCircleCapHomEquiv_symm_one {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    (matchingCircleCapHomEquiv a q hinj).symm 1 = (MatchingModel.obj P a q).circleCap := by
  change _ ≫ (identityHomEquiv _ (matching_scalar a (q + (-1))) hinj).symm 1 = _
  rw [identityHomEquiv_symm_one, Category.comp_id]

end ExoticS4.Gl2.Tangle.FoamCat
