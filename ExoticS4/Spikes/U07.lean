module

public import ExoticS4.Lib.Annular.WirePoint
public import Mathlib.CategoryTheory.Functor.Const

/-!
# Regression for the field-point annular wire

Every field-point wire homomorphism has a constant-source extension, which recovers
the same homomorphism at the base field. Thus the old field-point requirements do
not determine a wire on dual numbers (X lines 4355–4374 and 4399–4405).
-/

@[expose] public noncomputable section

open CategoryTheory PowerSeries

namespace ExoticS4.Annular.U07

variable {k : Type} [Field k]

/-- Scalar extension from the base field to a coefficient algebra. -/
def fromBase (A : CommAlgCat k) : CommAlgCat.of k k ⟶ A :=
  CommAlgCat.ofHom (Algebra.ofId k A)

/-- The countermodel extends any field-point wire by keeping its source constant.
In particular every old Iwahori, reflection, and bijectivity equation at the base
field can use exactly its original group and homomorphism. -/
def constantWire {P : GrpCat} (ν : P ⟶ (ArcGroup.Jg k).obj (CommAlgCat.of k k)) :
    (Functor.const (CommAlgCat k)).obj P ⟶ ArcGroup.Jg k where
  app A := ν ≫ (ArcGroup.Jg k).map (fromBase A)
  naturality {A B} f := by
    have h : fromBase A ≫ f = fromBase B :=
      CommAlgCat.hom_ext (AlgHom.ext fun a => f.hom.commutes a)
    simpa only [Functor.const_obj_map, Category.assoc, ← Functor.map_comp, h] using
      (Category.id_comp (ν ≫ (ArcGroup.Jg k).map (fromBase B)))

/-- The old field-point map is recovered verbatim. -/
theorem constantWire_atBase {P : GrpCat} (ν : P ⟶ (ArcGroup.Jg k).obj (CommAlgCat.of k k)) :
    (constantWire ν).app (CommAlgCat.of k k) = ν := by
  change ν ≫ (ArcGroup.Jg k).map (fromBase (CommAlgCat.of k k)) = ν
  rw [show fromBase (CommAlgCat.of k k) = 𝟙 _ from rfl, (ArcGroup.Jg k).map_id]
  exact Category.comp_id ν

/-- A constant group functor has only the trivial based dual-number point. The required
upper jet has a nonzero coefficient in its off-diagonal entry. -/
theorem constantWire_missesJet {P : GrpCat} (ν : P ⟶ (ArcGroup.Jg k).obj (CommAlgCat.of k k)) :
    ¬ DetectsWireJet (constantWire ν) := by
  rintro ⟨x, hx, hjet⟩
  change x = 1 at hx
  subst x
  rw [map_one] at hjet
  have h : coeff 1 ((1 : (ArcGroup.Jg k).obj (wireDual k)).val.val 0 1) =
      coeff 1 ((upperWireJet k).val.val 0 1) :=
    congrArg (fun g : (ArcGroup.Jg k).obj (wireDual k) => coeff 1 (g.val.val 0 1)) hjet
  have hz : coeff 1 ((1 : Matrix (Fin 2) (Fin 2) (PowerSeries (DualNumber k))) 0 1) = 0 := by
    simp
  change coeff 1 ((1 : Matrix (Fin 2) (Fin 2) (PowerSeries (DualNumber k))) 0 1) =
    coeff 1 ((upperWireJet k).val.val 0 1) at h
  rw [hz, upperWireJet_coeff] at h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h.symm)

/-- The identity on the field-point target passes the old bijectivity check while
its constant extension fails the new wire contract. Old finite-order surjectivity
then follows by applying bijectivity before truncation. -/
theorem identityWire_regression (k : Type) [Field k] :
    Function.Bijective ((constantWire (𝟙 ((ArcGroup.Jg k).obj (CommAlgCat.of k k)))).app
      (CommAlgCat.of k k)) ∧
    ¬ DetectsWireJet (constantWire (𝟙 ((ArcGroup.Jg k).obj (CommAlgCat.of k k)))) := by
  exact ⟨by rw [constantWire_atBase]; exact Function.bijective_id, constantWire_missesJet _⟩

end ExoticS4.Annular.U07
