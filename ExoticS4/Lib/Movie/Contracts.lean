/-
Statement schemas for geometric movie presentation and completeness (F l.578-605).
-/
module

public import Mathlib.Logic.Relation

/-!
# A contract for geometric realization of a movie language

`Syntax` is supplied data, not an asserted construction. In the intended application
`G` is the existing type of smooth framed fillings with fixed boundary and labels;
`Presentation` must include the chosen diagrams, collars, charts, poles and cut levels.
`step` must be independently defined by the allowed local templates. Defining it to
mean geometric isotopy would erase the entire completeness obligation.

The main statements are the propositions `Presents`, `Complete`, `Sound` and
`Relative`. They deliberately have no universal existence theorem for arbitrary
syntax. The concrete outstanding geometric targets are in `Geometric.lean`.

This file proves only the logical descent step once a genuine presentation theorem
and invariance for each generating move have been supplied. It does not prove any
movie theorem or Khovanov identity.
-/

@[expose] public section

namespace ExoticS4.Movie

universe u v w z

/-- Data to be constructed by the movie-language worker. `represents` must be tied to
geometric realization; `step` must enumerate local changes, including placement paths,
distant exchanges, and spherical transport when relevant. No field is admitted data. -/
structure Syntax (G : Type u) where
  /-- Movies with all geometric presentation choices included. -/
  Presentation : Type v
  /-- Realization up to the specified boundary-fixed geometric isotopy. -/
  represents : Presentation → G → Prop
  /-- One allowed local comparison, with exterior and boundary data. -/
  step : Presentation → Presentation → Prop

namespace Syntax

variable {G : Type u} (S : Syntax.{u, v} G)

/-- F l.582-586: every geometric input has a movie. For a fixed hierarchy this
quantifies over every filling of that hierarchy, not only the displayed torus. -/
def Presents : Prop := ∀ g, ∃ m, S.represents m g

/-- F l.587-601: any two presentations of isotopic geometric inputs are joined by
finitely many generating comparisons. For the ball syntax these include the framed,
oriented relative Carter-Saito variants. For spherical syntax include pole changes;
for cut syntax include the overlap-cylinder/band comparisons of F l.698-708. -/
def Complete (isotopic : G → G → Prop) : Prop :=
  ∀ m n g h, S.represents m g → S.represents n h → isotopic g h →
    Relation.EqvGen S.step m n

/-- Each listed comparison really preserves the prescribed geometric isotopy class.
This prevents the contract from treating an arbitrary formal relation as geometry. -/
def Sound (isotopic : G → G → Prop) : Prop :=
  ∀ m n g h, S.represents m g → S.represents n h → S.step m n → isotopic g h

/-- Relative presentation: `admissible b` specifies agreement on the protected collars,
cut charts and label collars. `representsRel` must record that agreement geometrically;
relative completeness is `Complete` for the corresponding restricted syntax. -/
def Relative {B : Type w} (admissible : B → G → Prop)
    (representsRel : B → S.Presentation → G → Prop) : Prop :=
  ∀ b g, admissible b g → ∃ m, S.represents m g ∧ representsRel b m g

/-- F l.601-605: closure of the generating comparisons preserves an evaluation if
each generating comparison does. This purely logical leaf has no smooth hypotheses. -/
theorem eval_eq_of_moves {V : Type z} (eval : S.Presentation → V)
    (hstep : ∀ m n, S.step m n → eval m = eval n) {m n : S.Presentation}
    (hmn : Relation.EqvGen S.step m n) : eval m = eval n := by
  exact Relation.EqvGen.rec (fun x y h => hstep x y h) (fun _ => rfl)
    (fun _ _ _ h => h.symm) (fun _ _ _ _ _ h₁ h₂ => h₁.trans h₂) hmn

/-- Once completeness and local algebraic invariance are proved, any two movies of
isotopic fillings have equal evaluations. All geometric assumptions remain explicit. -/
theorem eval_eq_of_isotopic {isotopic : G → G → Prop} (hc : S.Complete isotopic)
    {V : Type z} (eval : S.Presentation → V)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    {m n : S.Presentation} {g h : G} (hm : S.represents m g) (hn : S.represents n h)
    (hgh : isotopic g h) : eval m = eval n := by
  exact S.eval_eq_of_moves eval hstep (hc m n g h hm hn hgh)

end Syntax

end ExoticS4.Movie
