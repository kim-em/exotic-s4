/- The local Hom certificate of MM5 (F l.1201–1232, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM5Mixed
public import ExoticS4.Lib.Gl2.Tangle.Movie.StackScalar

/-!
# The MM5 clips on the Hom line of a braid

A three-strand word of signed crossings is invertible under stacking, so its endomorphisms are
the multiples of the identity up to homotopy. On this line every MM5 clip, for both uniform signs
and the four mixed signs and in both time orders, has coefficient one.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Movie.MM5
open CategoryTheory ReidemeisterThree MovieTool

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- A signed three-crossing word is invertible under stacking. -/
def signedWordInverse (left p q r : Bool) : StackInverse (P := P) (k := k)
    (signedWord left p q r)
    (stack (Movie.MM6.braidCrossing left (!r)) (stack (Movie.MM6.braidCrossing (!left) (!q))
      (Movie.MM6.braidCrossing left (!p)))) :=
  match left with
  | true => ((StackInverse.crossing true p).stack (.crossing false q)).stack (.crossing true r)
  | false => ((StackInverse.crossing false p).stack (.crossing true q)).stack (.crossing false r)

/-- Endomorphisms of a signed three-crossing word are multiples of the identity, up to homotopy
(F l.1201–1232). -/
def signedWordSimple (left p q r : Bool) (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) (signedWord (P := P) (k := k) left p q r).complex
      (signedWord left p q r).complex :=
  (signedWordInverse left p q r).simple hinj

private theorem coefficient_one {D : Diagram P k (Fin 3)}
    (S : Cx.SimpleLocalHom (k := k) D.complex D.complex) (hS : S.generator = 𝟙 _)
    {φ : D.complex ⟶ D.complex} (h : Cx.Homotopic φ (𝟙 _)) : S.coefficient φ = 1 := by
  have e : Cx.smulMap (1 : k) S.generator = 𝟙 D.complex := by
    rw [hS]
    exact Cx.hom_ext (funext fun i => funext fun j => one_smul k _)
  exact (S.coefficient_homotopic (h.trans (.of_eq e.symm))).trans (S.coefficient_smul 1)

/-- Both MM5 clips with uniform signs have coefficient one. -/
theorem uniform_coefficients (positive : Bool) (hinj : Function.Injective (algebraMap k R)) :
    (signedWordSimple (P := P) true positive positive positive hinj).coefficient
        ((leftClip positive).map (uniformEventMap positive)) = 1 ∧
      (signedWordSimple (P := P) false positive positive positive hinj).coefficient
        ((rightClip positive).map (uniformEventMap positive)) = 1 :=
  ⟨coefficient_one _ rfl (uniformComparison positive).1,
    coefficient_one _ rfl (uniformComparison positive).2⟩

/-- All MM5 clips with mixed signs have coefficient one, in both time orders. -/
theorem mixed_coefficients (p q : Bool) (hinj : Function.Injective (algebraMap k R)) :
    (signedWordSimple (P := P) true p q (!p) hinj).coefficient
        ((Mixed.clip true p q).map (Mixed.eventMap p q)) = 1 ∧
      (signedWordSimple (P := P) false (!p) q (!!p) hinj).coefficient
        ((Mixed.clip false p q).map (Mixed.eventMap p q)) = 1 :=
  ⟨coefficient_one _ rfl (Mixed.comparison true p q),
    coefficient_one _ rfl (Mixed.comparison false p q)⟩

end ExoticS4.Gl2.Tangle.Movie.MM5
