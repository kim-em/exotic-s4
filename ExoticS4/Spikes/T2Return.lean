module

public import ExoticS4.Spikes.T2BarTwo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The return saddle in the two placed T2 cubes

F l.1213–1215, 1346–1354, 2564–2574. Matrices act on columns in the
delooped bases of T2. The ordinary return uses the merge row on the circle.
The intermediate bank carries the dual dot, so its return has the opposite
phase. Both crossing orders use the same formulas with different values of
the cube sign. All entries are polynomial expressions in the foam generators.
-/

@[expose] public section

namespace ExoticS4.Spikes.T2

open Gl2

variable {R : Type*} [CommRing R] [Invertible (2 : R)] (P : Pigments R)
    (x y z : Bool) (e : R)

local notation "a" => saddle P x y
local notation "b" => saddle P x z
local notation "c" => saddle P y z
local notation "X" => dot P x
local notation "Y" => dot P y

/-- Inclusion of the survivor in the incoming cube (F l.1272–1283, 1348–1350). -/
def includeBefore : Matrix (Fin 5) (Fin 1) R := !![0; -e; -c; 0; 0]

/-- Projection from the outgoing cube, retaining the dotted summand
(F l.1272–1283, 1348–1350). -/
def projectAfter : Matrix (Fin 1) (Fin 5) R := !![0, 0, -e * b, 1, 0]

/-- Contract the dotted cup against the initial vertex and the top vertex
against the cup on the incoming side (F l.1272–1283, 1348–1350). -/
def beforeH : Matrix (Fin 5) (Fin 5) R :=
  !![0, 0, 0, e, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]

/-- The two corresponding pivots on the outgoing side (F l.1272–1283, 1348–1350). -/
def afterH : Matrix (Fin 5) (Fin 5) R :=
  !![0, 0, 1, 0, 0; 0, 0, 0, 0, -e; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]

/-- Return through the incoming cube with its circle merge at the second
middle vertex (F l.1229–1232, 1346–1350). -/
def beforeReturn : Matrix (Fin 4) (Fin 5) R :=
  !![b, 0, 0, 0, 0; 0, b, 0, 0, 0; 0, 0, 1, X, 0; 0, 0, 0, 0, a]

/-- Return through the dual marked bank. The merge at the first middle
vertex uses the bottom cup pigment (F l.1213–1215, 1346–1350). -/
def afterReturn : Matrix (Fin 4) (Fin 5) R :=
  !![-a, 0, 0, 0, 0; 0, -1, -Y, 0, 0; 0, 0, 0, -c, 0; 0, 0, 0, 0, -c]

/-- Incoming turnback contraction in the placed coordinates (F l.1348–1350). -/
theorem before_contraction (he : e ^ 2 = 1) :
    beforeD P y z e * beforeH e + beforeH e * beforeD P y z e =
      1 - includeBefore P y z e * projectBefore P y z e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [beforeD, beforeH, includeBefore, projectBefore] <;>
    ring_nf <;> simp [he, saddle_sq, add_comm]

/-- Outgoing turnback contraction in the placed coordinates (F l.1348–1350). -/
theorem after_contraction (he : e ^ 2 = 1) :
    afterD P x z e * afterH e + afterH e * afterD P x z e =
      1 - includeAfter P x z e * projectAfter P x z e := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [afterD, afterH, includeAfter, projectAfter] <;>
    ring_nf <;> simp [he, saddle_sq]

/-- The two survivor maps missing from the original T2 square are closed
and each projection splits its inclusion (F l.1348–1350). -/
theorem survivor_faces (he : e ^ 2 = 1) :
    beforeD P y z e * includeBefore P y z e = 0 ∧
    projectAfter P x z e * afterD P x z e = 0 ∧
    projectBefore P y z e * includeBefore P y z e = 1 ∧
    projectAfter P x z e * includeAfter P x z e = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [beforeD, includeBefore, projectAfter, afterD, projectBefore, includeAfter] <;>
    ring_nf <;> simp [he]

/-- A primitive for moving the reverse saddle through one placed wire.
The two nonzero entries are a saddle and a cylinder (F l.1346–1354, 2564–2574). -/
def returnH : Matrix (Fin 4) (Fin 5) R :=
  !![0, 0, 0, -e * b, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, -1; 0, 0, 0, 0, 0]

/-- The placed reverse saddle commutes with each cube differential
(F l.1346–1354). -/
theorem return_chain :
    braidD P x y z e * beforeReturn P x y z = beforeReturn P x y z * beforeD P y z e ∧
    braidD P x y z e * afterReturn P x y z = afterReturn P x y z * afterD P x z e := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [braidD, beforeReturn, afterReturn, beforeD, afterD] <;> ring_nf <;>
    (try simp only [saddle_sq]) <;> first | solve | ring |
      cases x <;> cases y <;> cases z <;> simp [saddle]

/-- The Hom boundary is the return defect for the signed turnback slide.
This identity needs no inverse dot or specialization (F l.1346–1354, 2564–2574). -/
theorem return_boundary (he : e ^ 2 = 1) :
    braidD P x y z e * returnH P x z e + returnH P x z e * beforeD P y z e =
      afterReturn P x y z * includeAfter P x z e * projectBefore P y z e -
        beforeReturn P x y z := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [braidD, returnH, beforeD, afterReturn, includeAfter, projectBefore, beforeReturn] <;>
    ring_nf <;> (try simp only [he, saddle_sq]) <;> try ring
  cases x <;> cases y <;> cases z <;> simp [saddle, mul_assoc, mul_left_comm]

/-- Decompose any closed even map between the two placed turnback cubes
into its lifted survivor entry and an explicit Hom boundary (F l.1337–1350).
The formula keeps the order of both endpoint contractions. -/
theorem hom_compression (he : e ^ 2 = 1) (f : Matrix (Fin 5) (Fin 5) R)
    (hf : afterD P x z e * f = f * beforeD P y z e) :
    let left := includeAfter P x z e * projectAfter P x z e
    let right := includeBefore P y z e * projectBefore P y z e
    let H := afterH e * f + left * f * beforeH e
    afterD P x z e * H + H * beforeD P y z e = f - left * f * right := by
  let left := includeAfter P x z e * projectAfter P x z e
  have hc : afterD P x z e * left = left * afterD P x z e := by
    rw [show afterD P x z e * left =
      (afterD P x z e * includeAfter P x z e) * projectAfter P x z e from
        (Matrix.mul_assoc _ _ _).symm, (flat_faces P x y z e he).2, Matrix.zero_mul,
      show left * afterD P x z e =
        includeAfter P x z e * (projectAfter P x z e * afterD P x z e) from Matrix.mul_assoc _ _ _,
      (survivor_faces P x y z e he).2.1, Matrix.mul_zero]
  change afterD P x z e * (afterH e * f + left * f * beforeH e) +
    (afterH e * f + left * f * beforeH e) * beforeD P y z e =
      f - left * f * (includeBefore P y z e * projectBefore P y z e)
  have hA : afterD P x z e * afterH e + afterH e * afterD P x z e = 1 - left :=
    after_contraction P x z e he
  linear_combination (norm := noncomm_ring) hA * f - afterH e * hf +
    left * f * before_contraction P y z e he + hc * f * beforeH e + left * hf * beforeH e

/-- The phase of the two return readings is compatible with the same disk
relation at each bank: saddle, reverse saddle, saddle is twice the cap dot
on the saddle. The intermediate dot is dual (F l.1196–1200, 1213–1215). -/
theorem return_dot_normalization :
    beforeSaddle P x y z * beforeReturn P x y z * beforeSaddle P x y z =
      (2 * X) • beforeSaddle P x y z ∧
    afterSaddle P x y z * afterReturn P x y z * afterSaddle P x y z =
      (2 : R) • (afterDot P x z * afterSaddle P x y z) := by
  rw [after_dot_saddle]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [beforeSaddle, afterSaddle, beforeReturn, afterReturn] <;> ring_nf
  all_goals rw [show ∀ i j, saddle P i j ^ 3 =
    (dot P i + dot P j) * saddle P i j from fun i j =>
      (pow_succ (saddle P i j) 2).trans (congrArg (· * saddle P i j) (saddle_sq P i j))]
  all_goals cases x <;> cases y <;> cases z <;> simp [saddle] <;> ring

section Foam

open CategoryTheory Gl2.Tangle

variable (k : Type*) [CommRing k] [Algebra k R]

/-- The second turnback in T2, with its two open arcs labelled by the
top-cap and through pigments (F l.1229–1232, 1346–1350). -/
abbrev secondTurnback (q : ℤ) : FoamCat P k (Fin 3) :=
  ⟨Fin 3, ⟨Equiv.swap 0 2, Function.Embedding.refl _⟩, q⟩

/-- The dotted-cup summand maps by the signed saddle to the shifted initial
through vertex. Its coefficient is the first block of the return primitive
(F l.1279–1283, 1346–1354). -/
noncomputable def returnSaddleBlock (negativeFirst : Bool) :
    secondTurnback P k (-1) ⟶ (secondTurnback P k (-1)).surgery 0 2 :=
  let f := (secondTurnback P k (-1)).saddle (show (0 : Fin 3) ≠ 2 by decide)
  if negativeFirst then -f else f

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- The surgery target is the through matching of stored shift zero,
including the quantum shift one of the return map (F l.1279–1283). -/
theorem returnSaddleBlock_target :
    (secondTurnback P k (-1)).surgery 0 2 =
      (⟨Fin 3, ⟨1, Function.Embedding.refl _⟩, 0⟩ : FoamCat P k (Fin 3)) := by
  simp [FoamCat.surgery, secondTurnback, Web.surgery]

/-- On every colouring, the saddle and the negative cylinder give the two
nonzero blocks of the computed Hom primitive as actual integral foams
(F l.1229–1232, 1346–1354). -/
theorem return_blocks_val (negativeFirst : Bool) :
    (returnSaddleBlock P k negativeFirst).val = Matrix.diagonal (fun t : Fin 3 → Bool =>
      returnH P (t 0) (t 2) (if negativeFirst then 1 else -1) 0 3) ∧
    (-(𝟙 (secondTurnback P k 1))).val = Matrix.diagonal (fun t : Fin 3 → Bool =>
      returnH P (t 0) (t 2) (if negativeFirst then 1 else -1) 2 4) := by
  constructor
  · cases negativeFirst <;> first
      | change Matrix.diagonal _ = _
      | change -(Matrix.diagonal _) = _; erw [Matrix.diagonal_neg]
    all_goals apply congrArg Matrix.diagonal
    all_goals funext t; by_cases h : t 0 = t 2 <;>
      simp [returnH, secondTurnback, Web.Adm, saddle, Web.chi, h]
  · change -(Matrix.diagonal _) = _
    erw [Matrix.diagonal_neg]
    exact congrArg Matrix.diagonal (funext fun t => by
      simp [returnH, secondTurnback, Web.Adm, Web.chi])

end Foam
end ExoticS4.Spikes.T2
