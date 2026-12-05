/-
The zero-crossing coefficient check for the gl₂ sweep-around normalization.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Relations
public import ExoticS4.Lib.Gl2.Tangle.Morse

/-!
# Empty-braid check of the sweep normalization

Morrison–Walker–Wedrich, arXiv:1907.12194, Section 3.3, decorate an R1 cup or cap with
`∑ (a+b=N-1) X^a Y^b`. For gl₂ this is `X + Y`, with `X` on the old strand and `Y` on
the added circle. Their empty-braid normalization test is cup followed by decorated cap,
or decorated cup
followed by cap. Both give the identity, with coefficient +1 on both pigments. The transport
of these oriented-web dot conventions to shaded R1 matrices is not constructed here: since
the old-strand-dot sphere term vanishes, this test cannot distinguish `X+Y` from `Y-X`.
`SweepAround/DotTransport.lean` supplies a saddle kernel check that does distinguish them:
the shaded difference kills the saddle, while the shaded sum has a nonzero coefficient.

Here these component calculations use the actual `Web.birthMat`, `deathMat`, `dotMat`
and `FoamCat` shifts of F lines 1279–1283. They hold before specializing `T`, so they also
hold in the undeformed theory. This checks the normalization, not the identification with
the full R1 chain maps or with a geometrically realized spherical movie.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

namespace Web

variable {C E : Type} {R : Type*} [CommRing R] [Fintype E] [DecidableEq E]
  [Invertible (2 : R)] (P : Pigments R) (W : Web C E)

/-- An old-strand dot slides past a circle birth without a sign. -/
theorem birthMat_dotMat_some (a : E) :
    W.birthMat P ⬝ W.addCircle.dotMat P (some a) = W.dotMat P a ⬝ W.birthMat P := by
  ext σ τ
  simp only [dotMat, Matrix.mul_diagonal, Matrix.diagonal_mul, birthMat]
  by_cases hs : τ ∘ some = σ
  · have ha : τ (some a) = σ a := congrFun hs a
    simp only [addCircle_adm, hs, and_true, Pigments.dot, ha]
    ring
  · simp [hs, chi]

/-- The old-strand-dot sphere term is zero; it cannot change the normalization. -/
theorem birthMat_dotMat_some_deathMat (a : E) :
    (W.birthMat P ⬝ W.addCircle.dotMat P (some a)) ⬝ W.deathMat P = 0 := by
  rw [birthMat_dotMat_some, Matrix.mul_assoc, birthMat_mul_deathMat, Matrix.mul_zero]

/-- Cup followed by the gl₂ decorated cap has coefficient +1 (the front normalization test).
The `X` contribution is an undotted sphere and the `Y` contribution is a dotted sphere. -/
theorem cup_decoratedCap (a : E) :
    W.birthMat P ⬝ ((W.addCircle.dotMat P (some a) + W.addCircle.dotMat P none) ⬝
      W.deathMat P) = W.proj := by
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc,
    birthMat_dotMat_some_deathMat, birthMat_mul_dotMat_mul_deathMat, zero_add]

/-- Decorated cup followed by cap gives the same +identity (back normalization test). -/
theorem decoratedCup_cap (a : E) :
    (W.birthMat P ⬝ (W.addCircle.dotMat P (some a) + W.addCircle.dotMat P none)) ⬝
      W.deathMat P = W.proj := by
  simpa only [Matrix.mul_assoc] using W.cup_decoratedCap P a

end Web

open CategoryTheory Web

namespace FoamCat

variable {C : Type} {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The gl₂ `X+Y` decorated cup component, of foam degree +1. -/
def sweepDecoratedCup (X : FoamCat P k C) (a : X.E) : X ⟶ X.withCircle 1 :=
  homMk (X.web.birthMat P ⬝
    (X.web.addCircle.dotMat P (some a) + X.web.addCircle.dotMat P none))
    (((IsFoam.birth X.web).comp
      ((IsFoam.dot X.web.addCircle (some a)).add (IsFoam.dot X.web.addCircle none))).of_eq
        (by simpa only [withCircle] using
          (show (-1 : ℤ) + 2 = X.shift + 1 - X.shift from by omega)))

/-- The gl₂ `X+Y` decorated cap component, of foam degree +1. -/
def sweepDecoratedCap (X : FoamCat P k C) (a : X.E) : X.withCircle (-1) ⟶ X :=
  homMk ((X.web.addCircle.dotMat P (some a) + X.web.addCircle.dotMat P none) ⬝
    X.web.deathMat P)
    ((((IsFoam.dot X.web.addCircle (some a)).add (IsFoam.dot X.web.addCircle none)).comp
      (IsFoam.death X.web)).of_eq
        (by simpa only [withCircle] using
          (show (2 : ℤ) + (-1) = X.shift - (X.shift + (-1)) from by omega)))

/-- The cup/decorated-cap normalization composite is exactly +identity. -/
theorem birth_sweepDecoratedCap (X : FoamCat P k C) (a : X.E) :
    X.birth ≫ X.sweepDecoratedCap a = 𝟙 X :=
  hom_ext (X.web.cup_decoratedCap P a)

/-- The decorated-cup/cap normalization composite is exactly +identity. -/
theorem sweepDecoratedCup_death (X : FoamCat P k C) (a : X.E) :
    X.sweepDecoratedCup a ≫ X.death = 𝟙 X :=
  hom_ext (X.web.decoratedCup_cap P a)

end FoamCat

end ExoticS4.Gl2.Tangle
