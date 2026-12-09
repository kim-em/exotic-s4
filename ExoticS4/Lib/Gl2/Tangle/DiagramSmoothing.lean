/- The resolutions of a diagram as surgeries on one web (F l.1194–1198, 1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Diagram

/-!
# The resolutions of a diagram

Surgery does not change the arcs of a web. Hence all resolutions of a diagram are surgeries on
the web of its first smoothings, at one pair of arcs for each crossing.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open Equiv CategoryTheory

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*}

namespace FoamCat

/-- Surgery at the pairs of arcs in a list, the last pair first. -/
def surgeries {C : Type} (X : FoamCat P k C) (l : List (X.E × X.E)) : FoamCat P k C :=
  ⟨X.E, ⟨(l.map fun p => swap p.1 p.2).prod * X.web.next, X.web.out⟩, X.shift + l.length⟩

theorem surgeries_nil {C : Type} (X : FoamCat P k C) : X.surgeries [] = X := by
  obtain ⟨E, ⟨next, out⟩, n⟩ := X
  simp [surgeries]

theorem surgeries_single {C : Type} (X : FoamCat P k C) (a b : X.E) :
    X.surgeries [(a, b)] = X.surgery a b := by
  simp [surgeries, surgery, Web.surgery]

/-- Surgery commutes with changing the pairing of the ends. -/
theorem surgeries_reglue {C : Type} (X : FoamCat P k C) (θ : Perm C) (l : List (X.E × X.E)) :
    (FoamCat.mk X.E ((X.surgeries l).web.reglue θ) (X.surgeries l).shift : FoamCat P k C) =
      (FoamCat.mk X.E (X.web.reglue θ) X.shift : FoamCat P k C).surgeries l := by
  simp only [surgeries, Web.reglue, mul_assoc]

private theorem prod_sumCongr {E F : Type} [DecidableEq E] [DecidableEq F] (l : List (E × E))
    (m : List (F × F)) :
    ((l.map (Prod.map Sum.inl Sum.inl) ++ m.map (Prod.map Sum.inr Sum.inr)).map
      fun p : (E ⊕ F) × (E ⊕ F) => swap p.1 p.2).prod =
      sumCongr (l.map fun p => swap p.1 p.2).prod (m.map fun p => swap p.1 p.2).prod := by
  have h₁ : ((l.map (Prod.map Sum.inl Sum.inl)).map
      fun p : (E ⊕ F) × (E ⊕ F) => swap p.1 p.2).prod =
      sumCongr (l.map fun p => swap p.1 p.2).prod (1 : Perm F) := by
    induction l with
    | nil => exact Perm.sumCongr_one.symm
    | cons p l ih =>
      simp only [List.map_cons, List.prod_cons, ih, Prod.map]
      rw [← Perm.sumCongr_swap_refl]
      exact (Perm.sumCongr_mul _ _ _ _).trans (congrArg _ (one_mul _))
  have h₂ : ((m.map (Prod.map Sum.inr Sum.inr)).map
      fun p : (E ⊕ F) × (E ⊕ F) => swap p.1 p.2).prod =
      sumCongr (1 : Perm E) (m.map fun p => swap p.1 p.2).prod := by
    induction m with
    | nil => exact Perm.sumCongr_one.symm
    | cons p m ih =>
      simp only [List.map_cons, List.prod_cons, ih, Prod.map]
      rw [← Perm.sumCongr_refl_swap]
      exact (Perm.sumCongr_mul _ _ _ _).trans (congrArg (sumCongr · _) (one_mul _))
  rw [List.map_append, List.prod_append, h₁, h₂]
  exact (Perm.sumCongr_mul _ _ _ _).trans (congrArg₂ sumCongr (mul_one _) (one_mul _))

/-- Surgeries on the two sides of a disjoint union. -/
theorem surgeries_tensor {C D : Type} (X : FoamCat P k C) (Y : FoamCat P k D)
    (l : List (X.E × X.E)) (m : List (Y.E × Y.E)) :
    tensorObj (X.surgeries l) (Y.surgeries m) = (tensorObj X Y).surgeries
      (l.map (Prod.map Sum.inl Sum.inl) ++ m.map (Prod.map Sum.inr Sum.inr)) := by
  have hw : (X.surgeries l).web.tensor (Y.surgeries m).web =
      ((tensorObj X Y).surgeries
        (l.map (Prod.map Sum.inl Sum.inl) ++ m.map (Prod.map Sum.inr Sum.inr))).web := by
    refine Web.ext ?_ rfl
    refine Eq.trans ?_ (congrArg (· * sumCongr X.web.next Y.web.next) (prod_sumCongr l m)).symm
    exact (Perm.sumCongr_mul _ _ _ _).symm
  have hs : (X.surgeries l).shift + (Y.surgeries m).shift = ((tensorObj X Y).surgeries
      (l.map (Prod.map Sum.inl Sum.inl) ++ m.map (Prod.map Sum.inr Sum.inr))).shift := by
    simp only [surgeries, tensorObj, List.length_append, List.length_map]
    push_cast
    ring
  exact congrArg₂ (fun w n => (⟨X.E ⊕ Y.E, w, n⟩ : FoamCat P k (C ⊕ D))) hw hs

end FoamCat

namespace Diagram

/-- The web in which every crossing has its first smoothing. -/
def smoothing {C : Type} : Diagram P k C → FoamCat P k C
  | .flat X => X
  | .positive X _ _ _ => X.shiftBy (-1)
  | .negative X _ _ _ => X
  | .tensor D E => FoamCat.tensorObj D.smoothing E.smoothing
  | .reglue θ D => ⟨D.smoothing.E, D.smoothing.web.reglue θ, D.smoothing.shift⟩
  | .close f D => ⟨D.smoothing.E, D.smoothing.web.reindex f, D.smoothing.shift⟩

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The arcs at the crossings with the second smoothing, in the order of the tensor factors. -/
def sites {C : Type} : (D : Diagram P k C) → D.complex.X.ι → List (D.smoothing.E × D.smoothing.E)
  | .flat _, _ => []
  | .positive _ a b _, i => match i with | false => [] | true => [(a, b)]
  | .negative _ a b _, i => match i with | false => [] | true => [(a, b)]
  | .tensor D E, i => (D.sites i.1).map (Prod.map Sum.inl Sum.inl) ++
      (E.sites i.2).map (Prod.map Sum.inr Sum.inr)
  | .reglue _ D, i => D.sites i
  | .close _ D, i => D.sites i

/-- Every resolution of a diagram is obtained by surgery from the first smoothings. -/
theorem resolution_eq {C : Type} : (D : Diagram P k C) → (i : D.complex.X.ι) →
    D.complex.X.X i = D.smoothing.surgeries (D.sites i)
  | .flat X, _ => X.surgeries_nil.symm
  | .positive X a b _, i => match i with
    | false => (X.shiftBy (-1)).surgeries_nil.symm
    | true => ((X.shiftBy (-1)).surgeries_single a b).symm
  | .negative X a b _, i => match i with
    | false => X.surgeries_nil.symm
    | true => (X.surgeries_single a b).symm
  | .tensor D E, i => (congrArg₂ FoamCat.tensorObj (D.resolution_eq i.1)
      (E.resolution_eq i.2)).trans (FoamCat.surgeries_tensor _ _ _ _)
  | .reglue θ D, i => (congrArg (FoamCat.reglue θ).obj (D.resolution_eq i)).trans
      (D.smoothing.surgeries_reglue θ _)
  | .close f D, i => congrArg (FoamCat.reindex f).obj (D.resolution_eq i)

end Diagram
end ExoticS4.Gl2.Tangle
