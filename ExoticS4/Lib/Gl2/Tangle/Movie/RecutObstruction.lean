/- A syntax obstruction to the unrecut MM7 clip (Bar-Natan Figure 12, l.1300). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Reidemeister

/-!
# MM7 requires a change of diagram presentation

The R1/R1/R2 circular clip cannot be a loop in the current free movie syntax.
Count the `reglue` constructors: R1 preserves their number, while R2 removal
lowers it by one. Context insertion preserves this difference. Consequently a
loop has total R2 weight zero, whereas the MM7 event word has weight minus one.
This is an obstruction to the syntax without recutting, not to the paper's move.

An endpoint cylinder supplied to `DiagramContext.mapBetween` acts on evaluated
complexes; `Movie` has no constructor for such a presentation change. A geometric
recutting interface must justify the cylinders before this obstruction can be
removed. Counts below concern expressions, not isotopy invariants of tangles.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MovieTool.RecutObstruction

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Number of explicit incoming-cut permutations in an expression. -/
def reglues {C : Type} : Diagram P k C → ℤ
  | .flat _ => 0
  | .positive _ _ _ _ => 0
  | .negative _ _ _ _ => 0
  | .tensor X Y => reglues X + reglues Y
  | .reglue _ X => reglues X + 1
  | .close _ X => reglues X

/-- Net R2 insertions minus removals of a primitive event. R1 and R3 have weight zero. -/
def eventWeight {C : Type} {X Y : Diagram P k C} : ReidemeisterEvent X Y → ℤ
  | .r1PositiveRemove => 0
  | .r1PositiveInsert => 0
  | .r1NegativeRemove => 0
  | .r1NegativeInsert => 0
  | .r2AntiparallelRemove => -1
  | .r2AntiparallelInsert => 1
  | .r2ParallelRemove => -1
  | .r2ParallelInsert => 1
  | .r3NegativeForward => 0
  | .r3NegativeBackward => 0
  | .r3PositiveForward => 0
  | .r3PositiveBackward => 0
  | .r3MixedForward _ _ => 0
  | .r3MixedBackward _ _ => 0

/-- Net R2 weight of the entire formal movie, including events in any exterior. -/
def weight {C : Type} {X Y : Diagram P k C} : Movie ReidemeisterEvent X Y → ℤ
  | .identity _ => 0
  | .morse _ => 0
  | .event e => eventWeight e
  | .then m n => weight m + weight n
  | .inContext _ m => weight m

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- A context adds the same number of permutation nodes to both endpoints. -/
theorem plug_reglues {C D : Type} (H : DiagramContext P k C D)
    (X Y : Diagram P k C) :
    reglues (H.plug Y) - reglues (H.plug X) = reglues Y - reglues X := by
  induction H <;> simp_all [DiagramContext.plug, reglues]

/-- Each actual primitive event has precisely the declared change of syntax. -/
theorem event_reglues {C : Type} {X Y : Diagram P k C} (e : ReidemeisterEvent X Y) :
    reglues Y = reglues X + eventWeight e := by
  cases e with
  | r3MixedForward p q => cases p <;> cases q <;> rfl
  | r3MixedBackward p q => cases p <;> cases q <;> rfl
  | _ => rfl

/-- The syntax count changes by the net R2 weight in every formal movie. -/
theorem movie_reglues {C : Type} {X Y : Diagram P k C}
    (m : Movie ReidemeisterEvent X Y) : reglues Y = reglues X + weight m := by
  induction m with
  | identity => simp only [weight, add_zero]
  | morse e => cases e <;> rfl
  | event e => exact event_reglues e
  | «then» m n hm hn => simpa only [weight, hm, add_assoc] using hn
  | @inContext C C' H D E m hm =>
      change reglues (H.plug E) = reglues (H.plug D) + weight m
      linear_combination (plug_reglues H D E) + hm

/-- Every loop has balanced R2 insertions and removals in the current syntax. -/
theorem loop_weight_zero {C : Type} {X : Diagram P k C}
    (m : Movie ReidemeisterEvent X X) : weight m = 0 := by
  linear_combination -(movie_reglues m)

/-- Two R1 insertions and one R2 removal have weight `-1`, so cannot form a
literal loop, even in arbitrary nested contexts. MM7 needs presentation changes. -/
theorem no_unrecut_mm7 {C : Type} {X : Diagram P k C}
    (m : Movie ReidemeisterEvent X X) : weight m ≠ -1 := by
  simpa only [loop_weight_zero m] using (by decide : (0 : ℤ) ≠ -1)

end ExoticS4.Gl2.Tangle.MovieTool.RecutObstruction
