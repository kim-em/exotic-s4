/-
Connectivity of the four Reidemeister-II resolutions (paper F l.1272-1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Basic
public import ExoticS4.Lib.Gl2.Tangle.Subdivision

/-!
# Bigon resolutions

The bigon has four arc labels before subdivision removal. We check its permutation,
state conditions, and presentation by subdivisions of the two post-move matchings.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open Equiv CategoryTheory

namespace Web

/-- The two smoothings, indexed by whether their ends are exchanged. -/
def smoothing (s : Bool) : Web Bool Bool :=
  ⟨if s then swap false true else 1, Function.Embedding.refl Bool⟩

/-- Resolve the two crossings of the bigon with smoothing indices `s`, `t`. -/
def bigonResolution (s t : Bool) : Web Bool (Bool ⊕ Bool) :=
  (((smoothing s).tensor (smoothing t)).reglue FoamCat.bigonPerm).reindex FoamCat.bigonEmb

/-- The complete arc permutation of a bigon resolution. This is the connectivity check
for the hand-derived RII statements in the skeleton (F l.1272-1283). -/
theorem bigonResolution_next (s t : Bool) (p : Bool ⊕ Bool) :
    (bigonResolution s t).next p = match p with
      | .inl false => .inr t
      | .inl true => .inl s
      | .inr false => .inl (!s)
      | .inr true => .inr (!t) := by
  have ho : ((smoothing s).tensor (smoothing t)).out p = p := by cases p <;> rfl
  change (((smoothing s).tensor (smoothing t)).reglue FoamCat.bigonPerm).next p = _
  conv_lhs => rw [← ho, reglue_next_out]
  rcases p with ((_ | _) | (_ | _)) <;> cases s <;> cases t <;>
    simp [tensor, smoothing, FoamCat.bigonPerm, swap_apply_def]

/-- The external cuts are the two `true` arcs. -/
theorem bigonResolution_out (s t b : Bool) :
    (bigonResolution s t).out b = bif b then .inr true else .inl true := by
  cases b <;> rfl

/-- Only the two internal junctions impose colour equalities. -/
theorem bigonResolution_adm (s t : Bool) (σ : Bool ⊕ Bool → Bool) :
    (bigonResolution s t).Adm σ ↔
      σ (.inr t) = σ (.inl false) ∧ σ (.inl (!s)) = σ (.inr false) := by
  simp [Adm, bigonResolution_next, Sum.forall, bigonResolution_out]

/-- The common four-arc labelling used for the subdivision presentations. -/
def bigonArcEquiv : Option (Option Bool) ≃ Bool ⊕ Bool where
  toFun
    | none => .inl false
    | some none => .inr false
    | some (some false) => .inl true
    | some (some true) => .inr true
  invFun
    | .inl false => none
    | .inl true => some (some false)
    | .inr false => some none
    | .inr true => some (some true)
  left_inv := by rintro (_ | (_ | (_ | _))) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl

/-- The `00` resolution is two arcs with two subdivisions. -/
theorem bigonResolution_false_false :
    bigonResolution false false =
      (((smoothing false).subdivide false).subdivide none).relabel bigonArcEquiv := by
  apply Web.ext
  · apply Equiv.ext
    rintro ((_ | _) | (_ | _)) <;>
      simp [bigonResolution_next, relabel, subdivide, surgery, addCircle, smoothing,
        bigonArcEquiv, swap_apply_def]
  · ext b
    cases b <;> rfl

/-- The `01` resolution is the exchanged matching, with two subdivisions. -/
theorem bigonResolution_false_true :
    bigonResolution false true =
      (((smoothing true).subdivide false).subdivide (some true)).relabel bigonArcEquiv := by
  apply Web.ext
  · apply Equiv.ext
    rintro ((_ | _) | (_ | _)) <;>
      simp [bigonResolution_next, relabel, subdivide, surgery, addCircle, smoothing,
        bigonArcEquiv, swap_apply_def]
  · ext b
    cases b <;> rfl

/-- The `10` resolution is two arcs and a bare circle, with one subdivision. -/
theorem bigonResolution_true_false :
    bigonResolution true false =
      ((smoothing false).addCircle.subdivide none).relabel bigonArcEquiv := by
  apply Web.ext
  · apply Equiv.ext
    rintro ((_ | _) | (_ | _)) <;>
      simp [bigonResolution_next, relabel, subdivide, surgery, addCircle, smoothing,
        bigonArcEquiv, swap_apply_def]
  · ext b
    cases b <;> rfl

/-- The `11` resolution is two arcs with two subdivisions. -/
theorem bigonResolution_true_true :
    bigonResolution true true =
      (((smoothing false).subdivide true).subdivide (some true)).relabel bigonArcEquiv := by
  apply Web.ext
  · apply Equiv.ext
    rintro ((_ | _) | (_ | _)) <;>
      simp [bigonResolution_next, relabel, subdivide, surgery, addCircle, smoothing,
        bigonArcEquiv, swap_apply_def]
  · ext b
    cases b <;> rfl

end Web

namespace FoamCat

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The vertices of the antiparallel RII complex are the four verified bigon resolutions. -/
theorem antiparallel_resolution_obj (i j : Bool) :
    (bigon (posCrossing₀ (P := P) (k := k)) negCrossing₀).X.X (i, j) =
      ⟨Bool ⊕ Bool, Web.bigonResolution i j,
        (bif i then 0 else -1) + (bif j then 1 else 0)⟩ := by
  cases i <;> cases j <;> rfl

/-- The parallel complex uses the opposite smoothing indices at both crossings. -/
theorem parallel_resolution_obj (i j : Bool) :
    (bigon ((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true)
      (swapArcs.negCrossing Bool.false_ne_true)).X.X (i, j) =
      ⟨Bool ⊕ Bool, Web.bigonResolution (!i) (!j),
        (bif i then 0 else -1) + (bif j then 1 else 0)⟩ := by
  cases i <;> cases j <;> try rfl
  all_goals change (⟨Bool ⊕ Bool, _, _⟩ : FoamCat P k Bool) = _
  all_goals congr 1
  all_goals simp [Cx.map, Functor.mapMat_, Pairing.tensor, Pairing.matObj, tensor,
    tensorObj, reglue, posCrossing, negCrossing, Cx.twoTerm, Cx.twoTermX, surgery, shiftBy,
    swapArcs, Web.surgery, Web.bigonResolution, Web.smoothing, cond, Equiv.swap_mul_self]

end FoamCat
end ExoticS4.Gl2.Tangle
