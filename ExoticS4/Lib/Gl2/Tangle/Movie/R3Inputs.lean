/- Exact signed R3 input targets for Type II clips (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeResolution

/-!
# The R3 maps and entries needed by the Type II move owners

The existing R3 development fixes left-associated three-crossing words on three
strands. This module fixes the six height-compatible signed versions in the same
presentation, including the order of the signs on the other word. It records the
exact map/coefficient target, independently of the movie event language. The
explicit matrices and shared events satisfying this target are supplied by
`ThreeMixedNormalization` and `SignedR3Events`. This module constructs no
Carter–Saito certificate and selects no equivalence from an existence theorem.

Both uniform signs and four mixed-sign versions are needed before bent/rotated
placements of MM6/MM8/MM10 can be instantiated. An all-oriented entry equal to
one fixes the local map convention; homotopy invariance of a complete clip's
chosen entry is a separate obligation. No arbitrary entry is declared invariant.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.MovieTool.R3Input
open CategoryTheory ReidemeisterThree
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The signs on `121` are compatible with an ordering of three sheet heights.
The two alternating triples would give a cyclic height ordering and are excluded. -/
def Compatible (p q r : Bool) : Prop := p = q ∨ q = r

instance (p q r : Bool) : Decidable (Compatible p q r) :=
  inferInstanceAs (Decidable (p = q ∨ q = r))

/-- The ordered signed `121` word, in the existing R3 parenthesization. -/
def leftSigned (p q r : Bool) : Diagram P k (Fin 3) :=
  stack (stack (first p) (second q)) (first r)

/-- The other word has reversed outer signs: `212` carries `(r,q,p)`. -/
def rightSigned (p q r : Bool) : Diagram P k (Fin 3) :=
  stack (stack (second r) (first q)) (second p)

/-- Exactly the six transitive height orders are requested. -/
theorem compatible_triples :
    ([(true, true, true), (true, true, false), (true, false, false),
      (false, true, true), (false, false, true), (false, false, false)].toFinset :
      Finset (Bool × Bool × Bool)) =
      (Finset.univ : Finset (Bool × Bool × Bool)).filter
        (fun t => Compatible t.1 t.2.1 t.2.2) := by
  decide

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Uniform signs recover the actual left endpoint already owned by k4r3. -/
theorem leftSigned_uniform (p : Bool) :
    leftSigned (P := P) (k := k) p p p = left p := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Uniform signs also recover the actual right endpoint. -/
theorem rightSigned_uniform (p : Bool) :
    rightSigned (P := P) (k := k) p p p = right p := rfl

/-- The all-oriented vertex on the first word uses its own three crossing signs. -/
def leftOriented (p q r : Bool) :
    (leftSigned (P := P) (k := k) p q r).complex.X.ι :=
  match p, q, r with
  | false, false, false => ((false, false), false)
  | false, false, true => ((false, false), true)
  | false, true, false => ((false, true), false)
  | false, true, true => ((false, true), true)
  | true, false, false => ((true, false), false)
  | true, false, true => ((true, false), true)
  | true, true, false => ((true, true), false)
  | true, true, true => ((true, true), true)

/-- On the second word the same vertex has the outer signs reversed. -/
def rightOriented (p q r : Bool) :
    (rightSigned (P := P) (k := k) p q r).complex.X.ι :=
  match p, q, r with
  | false, false, false => ((false, false), false)
  | false, false, true => ((true, false), false)
  | false, true, false => ((false, true), false)
  | false, true, true => ((true, true), false)
  | true, false, false => ((false, false), true)
  | true, false, true => ((true, false), true)
  | true, true, false => ((false, true), true)
  | true, true, true => ((true, true), true)

/-- The common nine-arc object at every all-oriented signed vertex. -/
def orientedObject : FoamCat P k (Fin 3) :=
  ⟨Arcs, resolution true false false false, 0⟩

/-- The signed source vertex has quantum shift zero and this exact web. -/
theorem left_oriented_obj (p q r : Bool) :
    (leftSigned (P := P) (k := k) p q r).complex.X.X (leftOriented p q r) =
      orientedObject := by
  cases p <;> cases q <;> cases r <;>
    simp only [leftSigned, leftOriented, stack_obj, first_positive_obj,
      second_positive_obj, first_negative_obj, second_negative_obj] <;> rfl

/-- The target vertex has the identical web, including for mixed signs. -/
theorem right_oriented_obj (p q r : Bool) :
    (rightSigned (P := P) (k := k) p q r).complex.X.X (rightOriented p q r) =
      orientedObject := by
  cases p <;> cases q <;> cases r <;>
    simp only [rightSigned, rightOriented, stack_obj, first_positive_obj,
      second_positive_obj, first_negative_obj, second_negative_obj] <;> rfl

/-- Extend a boundary colouring to the three copies of its strands. -/
def orientedState (σ : Fin 3 → Bool) : Arcs → Bool :=
  Sum.elim (Sum.elim σ σ) σ

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- These are admissible states of the computed common oriented web. -/
theorem orientedState_adm (σ : Fin 3 → Bool) :
    (orientedObject (P := P) (k := k)).web.Adm (orientedState σ) := by
  intro p _
  rcases p with ((i | i) | i) <;> fin_cases i
  all_goals simp [orientedObject, resolution_next, successor, smoothing, orientedState]

/-- The requested coefficient is anchored at +1 on the actual identity foam. -/
theorem oriented_identity_coefficient (σ : Fin 3 → Bool) :
    (𝟙 (orientedObject (P := P) (k := k)) :
      orientedObject (P := P) (k := k) ⟶ orientedObject).val
      (orientedState σ) (orientedState σ) = 1 := by
  simpa only [FoamCat.id_val, Web.proj, Matrix.diagonal_apply_eq] using
    (Web.chi_pos (orientedState_adm (P := P) (k := k) σ) :
      (Web.chi ((orientedObject (P := P) (k := k)).web.Adm (orientedState σ)) : R) = 1)

/-- Transport the forward all-oriented block to the computed common object.
Only equality cylinders are used; no existence theorem selects a map. -/
def forwardEntry {p q r : Bool}
    (φ : (leftSigned (P := P) (k := k) p q r).complex ⟶
      (rightSigned p q r).complex) : orientedObject (P := P) (k := k) ⟶ orientedObject :=
  eqToHom (left_oriented_obj p q r).symm ≫
    φ.f (leftOriented p q r) (rightOriented p q r) ≫
      eqToHom (right_oriented_obj p q r)

/-- The inverse event uses the same vertex and cylinders in the reverse order. -/
def backwardEntry {p q r : Bool}
    (φ : (rightSigned (P := P) (k := k) p q r).complex ⟶
      (leftSigned p q r).complex) : orientedObject (P := P) (k := k) ⟶ orientedObject :=
  eqToHom (right_oriented_obj p q r).symm ≫
    φ.f (rightOriented p q r) (leftOriented p q r) ≫
      eqToHom (left_oriented_obj p q r)

/-- The exact forward matrix entry requested from the R3 map implementation. -/
def forwardCoefficient {p q r : Bool}
    (φ : (leftSigned (P := P) (k := k) p q r).complex ⟶
      (rightSigned p q r).complex) (σ : Fin 3 → Bool) : R :=
  (forwardEntry φ).val (orientedState σ) (orientedState σ)

/-- The exact reverse-direction coefficient request. -/
def backwardCoefficient {p q r : Bool}
    (φ : (rightSigned (P := P) (k := k) p q r).complex ⟶
      (leftSigned p q r).complex) (σ : Fin 3 → Bool) : R :=
  (backwardEntry φ).val (orientedState σ) (orientedState σ)

/-- Local normalization audit for the explicit primitive maps.
This proposition does not assume a global movie certificate. -/
def OrientedNormalization {p q r : Bool}
    (e : Cx.HEquiv (leftSigned (P := P) (k := k) p q r).complex
      (rightSigned p q r).complex) : Prop :=
  (∀ σ, forwardCoefficient e.hom σ = 1) ∧
    (∀ σ, backwardCoefficient e.inv σ = 1)

/-- Primitive R3 input: explicit equivalences with both tested event directions
for all six compatible triples. `ThreeMixedNormalization.signedR3Input_target`
proves this proposition; the shared events are in `SignedR3Events`. -/
def Target : Prop :=
  ∀ p q r, Compatible p q r →
    ∃ e : Cx.HEquiv (leftSigned (P := P) (k := k) p q r).complex
      (rightSigned p q r).complex, OrientedNormalization e

end ExoticS4.Gl2.Tangle.MovieTool.R3Input
