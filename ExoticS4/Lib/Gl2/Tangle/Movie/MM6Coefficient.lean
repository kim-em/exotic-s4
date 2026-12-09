/- A coefficient determining the unit of MM6 (ETW Lemma 4.12, l.1900–1924; F l.1212–1232). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Unit
import all ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceDifferential

/-!
# A homotopy-invariant coefficient for MM6

Take the resolution of a braid into parallel strands, coloured so that the strands at each
crossing have different colours. Every saddle vanishes there, so the corresponding matrix entry
of a chain map depends only on its homotopy class.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open CategoryTheory

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- All differentials out of a resolution vanish on a given state. -/
def RowZero {C : Type} (K : Cx (FoamCat P k C)) (i : K.X.ι) (σ : (K.X.X i).E → Bool) : Prop :=
  ∀ t υ, (K.d i t).val σ υ = 0

/-- All differentials into a resolution vanish on a given state. -/
def ColumnZero {C : Type} (K : Cx (FoamCat P k C)) (j : K.X.ι) (τ : (K.X.X j).E → Bool) : Prop :=
  ∀ t υ, (K.d t j).val υ τ = 0

/-- An entry with vanishing outgoing row and incoming column is a homotopy invariant. -/
theorem entry_eq_of_homotopic {C : Type} {K L : Cx (FoamCat P k C)} {φ ψ : K ⟶ L}
    (h : Cx.Homotopic φ ψ) {i : K.X.ι} {j : L.X.ι} {σ : (K.X.X i).E → Bool}
    {τ : (L.X.X j).E → Bool} (hK : RowZero K i σ) (hL : ColumnZero L j τ) :
    (φ.f i j).val σ τ = (ψ.f i j).val σ τ := by
  let e : (K.X.X i ⟶ L.X.X j) →+ R :=
    { toFun := fun f => f.val σ τ, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have he := congrArg e (congrFun (congrFun h.some.eq i) j)
  simpa only [Mat_.add_apply, Mat_.comp_apply, map_add, map_sum, e, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, FoamCat.comp_val, Matrix.mul_apply, hK _ _, hL _ _, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add] using he

namespace ReidemeisterThree
open Movie.MM6

/-- Vanishing rows stack. -/
theorem rowZero_stack {D E : Diagram P k (Fin 3)} {i : D.complex.X.ι} {j : E.complex.X.ι}
    {σ : (D.complex.X.X i).E ⊕ (E.complex.X.X j).E → Bool}
    (hD : RowZero D.complex i (σ ∘ Sum.inl)) (hE : RowZero E.complex j (σ ∘ Sum.inr)) :
    RowZero (stack D E).complex (i, j) σ := by
  rintro ⟨i', j'⟩ υ
  by_contra hn
  have ha := (((stack D E).complex.d (i, j) (i', j')).property.supported _ _ hn).1
  refine hn ((stack_d_entry D E (i, j) (i', j') σ υ ha).trans ?_)
  unfold entry
  exact (congrArg₂ (· + ·) ((congrArg (· * _) (hD i' _)).trans (zero_mul _))
    ((congrArg (_ * ·) (hE j' _)).trans (mul_zero _))).trans (add_zero 0)

/-- Vanishing columns stack. -/
theorem columnZero_stack {D E : Diagram P k (Fin 3)} {i : D.complex.X.ι} {j : E.complex.X.ι}
    {τ : (D.complex.X.X i).E ⊕ (E.complex.X.X j).E → Bool}
    (hD : ColumnZero D.complex i (τ ∘ Sum.inl)) (hE : ColumnZero E.complex j (τ ∘ Sum.inr)) :
    ColumnZero (stack D E).complex (i, j) τ := by
  rintro ⟨i', j'⟩ υ
  by_contra hn
  have ha := (((stack D E).complex.d (i', j') (i, j)).property.supported _ _ hn).1
  refine hn ((stack_d_entry D E (i', j') (i, j) υ τ ha).trans ?_)
  unfold entry
  exact (congrArg₂ (· + ·) ((congrArg (· * _) (hD i' _)).trans (zero_mul _))
    ((congrArg (_ * ·) (hE j' _)).trans (mul_zero _))).trans (add_zero 0)

/-- The parallel resolution of a positive crossing is its last term. -/
theorem positive_row (σ : Fin 3 → Bool) :
    RowZero (first (P := P) (k := k) true).complex true σ ∧
      RowZero (second (P := P) (k := k) true).complex true σ :=
  ⟨fun t _ => by cases t <;> rfl, fun t _ => by cases t <;> rfl⟩

/-- The parallel resolution of a negative crossing is its first term. -/
theorem negative_column (τ : Fin 3 → Bool) :
    ColumnZero (first (P := P) (k := k) false).complex false τ ∧
      ColumnZero (second (P := P) (k := k) false).complex false τ :=
  ⟨fun t _ => by cases t <;> rfl, fun t _ => by cases t <;> rfl⟩

omit [Invertible (2 : R)] in
private theorem saddle_zero (W : Web (Fin 3) (Fin 3)) (a b : Fin 3) (σ υ : Fin 3 → Bool)
    (h : σ a ≠ σ b) : W.saddleMat P a b σ υ = 0 := by
  by_cases hs : σ = υ
  · subst hs
    simp [Web.saddleMat, Web.chi, h]
  · rw [Web.saddleMat, Matrix.diagonal_apply_ne _ hs]

/-- The saddle at the first site vanishes between strands of different colours. -/
theorem first_negative_row (σ : Fin 3 → Bool) (h : σ 0 ≠ σ 2) :
    RowZero (first (P := P) (k := k) false).complex false σ := fun t υ => by
  cases t
  · rfl
  · exact saddle_zero (strands (P := P) (k := k)).web 0 2 σ υ h

/-- The saddle at the second site vanishes between strands of different colours. -/
theorem second_negative_row (σ : Fin 3 → Bool) (h : σ 1 ≠ σ 2) :
    RowZero (second (P := P) (k := k) false).complex false σ := fun t υ => by
  cases t
  · rfl
  · exact saddle_zero (strands (P := P) (k := k)).web 1 2 σ υ h

end ReidemeisterThree

namespace Movie.MM6
open ReidemeisterThree

/-- Colour the parallel resolution of the source `1+ 2- 1- 2-` strand by strand. -/
def sourceState (σ : Fin 3 → Bool) : ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ⊕ Fin 3 → Bool :=
  Sum.elim (Sum.elim (Sum.elim σ σ) σ) σ

/-- The entry of a chain map between the parallel resolutions of the source and target of MM6. -/
def parallelEntry (σ : Fin 3 → Bool)
    (φ : (sourceDiagram (P := P) (k := k) true).complex ⟶ survivingPair.complex) : R :=
  (φ.f (((true, false), false), false) (false, false)).val (sourceState σ) (Sum.elim σ σ)

/-- If the third strand has a different colour from the other two, the parallel entry is a
homotopy invariant. -/
theorem parallelEntry_homotopic (σ : Fin 3 → Bool) (h₀ : σ 0 ≠ σ 2) (h₁ : σ 1 ≠ σ 2)
    {φ ψ : (sourceDiagram (P := P) (k := k) true).complex ⟶ survivingPair.complex}
    (h : Cx.Homotopic φ ψ) : parallelEntry σ φ = parallelEntry σ ψ := by
  have r₁ : RowZero (stack (first (P := P) (k := k) true) (second false)).complex (true, false)
      (Sum.elim σ σ) :=
    rowZero_stack (D := first (P := P) (k := k) true) (E := second false) (i := true) (j := false)
      (positive_row σ).1 (second_negative_row σ h₁)
  have r₂ : RowZero (stack (stack (first (P := P) (k := k) true) (second false))
      (first false)).complex ((true, false), false) (Sum.elim (Sum.elim σ σ) σ) :=
    rowZero_stack (D := stack (first (P := P) (k := k) true) (second false)) (E := first false)
      (i := (true, false)) (j := false) r₁ (first_negative_row σ h₀)
  have r₃ : RowZero (sourceDiagram (P := P) (k := k) true).complex (((true, false), false), false)
      (sourceState σ) :=
    rowZero_stack (D := stack (stack (first (P := P) (k := k) true) (second false)) (first false))
      (E := second false) (i := ((true, false), false)) (j := false) r₂ (second_negative_row σ h₁)
  have c : ColumnZero (survivingPair (P := P) (k := k)).complex (false, false) (Sum.elim σ σ) :=
    columnZero_stack (D := second (P := P) (k := k) false) (E := first false) (i := false)
      (j := false) (negative_column σ).2 (negative_column σ).1
  exact entry_eq_of_homotopic h r₃ c

/-- The unit comparing the two sides of MM6 is determined by their parallel entries. -/
theorem unit_parallelEntry (σ : Fin 3 → Bool) (h₀ : σ 0 ≠ σ 2) (h₁ : σ 1 ≠ σ 2) (u : kˣ)
    (h : Cx.Homotopic (uniformEquivalence (P := P) (k := k)).hom
      (Cx.smulMap (u : k) mixedEquivalence.hom)) :
    parallelEntry σ (uniformEquivalence (P := P) (k := k)).hom =
      algebraMap k R u * parallelEntry σ (mixedEquivalence (P := P) (k := k)).hom :=
  (parallelEntry_homotopic σ h₀ h₁ h).trans (Algebra.smul_def _ _)

end Movie.MM6

end ExoticS4.Gl2.Tangle
