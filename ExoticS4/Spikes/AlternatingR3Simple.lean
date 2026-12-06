module

public import ExoticS4.Spikes.AlternatingR3Grid

/-!
# The two equal-label simple foams of the alternating R3

ETW (3-6), (3-7), lines 1571–1626, and Bar-Natan Remark 4.6,
lines 1036–1042 of the published version. The reference surface has three
components: the cubic disk meeting six ends, the cap on the old circle,
and the cup on the new circle. In generic foam coordinates their weights
are respectively two saddle roots, an inverse root and an inverse root.

States use the pigments at top C, top A and bottom B in that order.
All four middle charts read the same three arcs and both circles. Their
enumerations may differ; every cut cylinder compares the colors on those
same five components. These matrices concern simple webs, before any
extension to an equivalence of crossing complexes.
-/

@[expose] public noncomputable section
namespace ExoticS4.Spikes.AlternatingR3

open Gl2 Gl2.Tangle

/-- The three pigments at the ordered incoming cuts. -/
abbrev Ends := Fin 3 → Bool
/-- Boundary pigments and the single surviving circle pigment. -/
abbrev OneCircle := Ends × Bool
/-- Middle coordinates in temporal order: open colors, born circle, dying circle. -/
abbrev TwoCircles := Ends × Bool × Bool

/-- The incoming ends are bottom A, top B, bottom C. Their partners in the
outgoing order (top C, top A, bottom B) after the two band switches. -/
theorem boundary_pairings :
    (Equiv.swap (0 : Fin 3) 1 : Fin 3 → Fin 3) = ![1,0,2] ∧
    (Equiv.swap (1 : Fin 3) 2 ∘ Equiv.swap 0 1) = ![2,0,1] := by decide

/-- Other outgoing arc meeting top A at the first band. -/
def firstPair (reverse : Bool) : Fin 3 := if reverse then 2 else 0
/-- Other outgoing arc meeting top A at the last band. -/
def lastPair (reverse : Bool) : Fin 3 := if reverse then 0 else 2

/-- The signed cup and band in the first antiparallel R2. In reverse
time the born circle is on the east. Each probe reads its incoming slice. -/
def insertionPhase : Bool → ℤ
  | false => (drawing true false false true).morseSign upperPoint *
      (drawing false false false true).morseSign westPoint
  | true => (drawing false true true false).morseSign lowerPoint *
      (drawing false false true false).morseSign eastPoint

/-- The cap precedes the second band. In forward time it kills the east circle. -/
def removalPhase : Bool → ℤ
  | false => (drawing false false true true).morseSign eastPoint *
      (drawing false false true false).morseSign lowerPoint
  | true => (drawing false false true true).morseSign westPoint *
      (drawing false false false true).morseSign upperPoint

theorem bent_phases (r : Bool) :
    insertionPhase r = (if r then 1 else -1) ∧ removalPhase r = (if r then 1 else -1) := by
  decide +revert

variable {R : Type*} [CommRing R] (P : Pigments R)

/-- Matrix of the signed cup-saddle: carry the open and old circle marks,
match the two incident open pigments, and create a new circle. -/
def bentBirth (r : Bool) : Matrix OneCircle TwoCircles R := fun x m =>
  if m.1 = x.1 then if m.2.2 = x.2 then if x.1 (firstPair r) = x.1 1 then
    (insertionPhase r : R) * (P.r (x.1 1) : R) * (↑(P.r m.2.1)⁻¹ : R) else 0 else 0 else 0

/-- Matrix of the signed cap-saddle on its distinct pair of outgoing arcs. -/
def bentDeath (r : Bool) : Matrix TwoCircles OneCircle R := fun m y =>
  if m.1 = y.1 then if m.2.1 = y.2 then if m.1 (lastPair r) = m.1 1 then
    (removalPhase r : R) * (↑(P.r m.2.2)⁻¹ : R) * (P.r (m.1 1) : R) else 0 else 0 else 0

/-- Compare both readings at all five physical marks. A crossed cut
enumeration transports a pigment to the same strip or circle. -/
def productRecut (a b : Equiv.Perm TwoCircles) : Matrix TwoCircles TwoCircles R :=
  (1 : Matrix TwoCircles TwoCircles R).submatrix a b

/-- The three middle product foams (R2+, R3+, R2+) have four potentially
different enumerations of the five marks. The two ends retain their cut ordering. -/
def fiveEvents (r : Bool) (a b c d : Equiv.Perm TwoCircles) : Matrix OneCircle OneCircle R :=
  Matrix.submatrix (bentBirth P r) id a * productRecut (R := R) a b *
    productRecut (R := R) b c * productRecut (R := R) c d * Matrix.submatrix (bentDeath P r) d id

/-- Summing across each product cylinder carries the unique middle coloring. -/
theorem cancel_recuts (r : Bool) (a b c d : Equiv.Perm TwoCircles) :
    fiveEvents P r a b c d = bentBirth P r * bentDeath P r := by
  simp only [fiveEvents, productRecut, Matrix.submatrix_mul_equiv, Matrix.mul_one,
    Matrix.submatrix_id_id]

/-- Read the disconnected cup and cap of the reference on opposite sides
of the cubic critical level, killing the old circle first. This lets the
native reading use different incoming slices from the five-event movie. -/
def referencePhase : Bool → ℤ
  | false => (drawing true false false true).morseSign eastPoint *
      (drawing false true false false).morseSign westPoint
  | true => (drawing false true true false).morseSign westPoint *
      (drawing true false false false).morseSign eastPoint

/-- The six-ended disk is connected, so every boundary end has the same
pigment. Its normalized Euler degree is two. The other components meet
one circle each and have normalized degree minus one. -/
def monkey (r : Bool) : Matrix OneCircle OneCircle R := fun x y =>
  if x.1 = y.1 ∧ x.1 0 = x.1 1 ∧ x.1 2 = x.1 1 then
    (referencePhase r : R) * (P.r (x.1 1) : R) ^ 2 *
      (↑(P.r x.2)⁻¹ : R) * (↑(P.r y.2)⁻¹ : R) else 0

theorem reference_phase (r : Bool) : referencePhase r = 1 := by decide +revert

/-- Both time directions agree entry by entry with the cubic disk, cup and cap. -/
theorem five_eq_monkey (r : Bool) (a b c d : Equiv.Perm TwoCircles) :
    fiveEvents P r a b c d = monkey P r := by
  rw [cancel_recuts]
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (x.1, y.2, x.2)]
  · cases r <;> simp [bentBirth, bentDeath, monkey, bent_phases, reference_phase,
      firstPair, lastPair] <;> split_ifs <;> simp_all <;> ring
  · rintro ⟨z, new, old⟩ _ h
    simp only [bentBirth, bentDeath]
    split_ifs <;> simp_all
  · simp

/-- In the equal physical pigment state, both enclosed circles are dual
to the open arcs by the measured dot phases. Their inverse roots turn
the two saddle roots into minus one in these endpoint bases. -/
theorem favorite_entry (r s : Bool) (a b c d : Equiv.Perm TwoCircles) :
    fiveEvents P r a b c d (fun _ => s, !s) (fun _ => s, !s) = -1 := by
  rw [five_eq_monkey]
  simp only [monkey, reference_phase, Int.cast_one, and_self, ite_true, one_mul]
  have hop : (P.r s : R) ^ 2 = -(P.r (!s) : R) ^ 2 := by
    cases s <;> simp only [Bool.not_false, Bool.not_true] <;> linear_combination P.sq_add_sq
  rw [hop]
  simp [pow_two, mul_assoc]

end ExoticS4.Spikes.AlternatingR3
