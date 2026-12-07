module

public import ExoticS4.Spikes.PantsCuts
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.IntervalCases

/-!
# The complete quantum-four slice on the cut matching generators

The three columns at length two are the words (2,0), (1,1), (0,2).
The four columns at length one are the two possible vertex dots for
each seam. Both dots occupy the vertices at length zero. Internal faces
of two adjacent letters vanish, and the end faces use the signs of the
two occupied seams (F 254–266, 427–438, X 4030–4055).
-/

@[expose] public section

namespace ExoticS4.PantsCuffMovie.CutFour

open Matrix

variable (k : Type*) [Field k] [CharZero k]

/-- The signed end faces at length two, ordered with the first seam
before the second (F 427–438). -/
def second : Matrix (Fin 4) (Fin 3) k :=
  !![1, -1, 0; 1, 1, 0; 0, 1, 1; 0, -1, 1]

/-- The end faces on the four singly dotted length-one words (F 427–438). -/
def first : Matrix (Fin 1) (Fin 4) k := !![-1, 1, -1, 1]

/-- Lift the doubly dotted vertex to the second basis word (F 427–438). -/
def liftVertex : Matrix (Fin 4) (Fin 1) k := !![0; 1; 0; 0]

/-- On the kernel of the first boundary, recover all three length-two
coefficients. The factor of two is invertible in F 238–239. -/
def liftEdge : Matrix (Fin 3) (Fin 4) k :=
  !![1, 0, 1/2, -1/2; 0, 0, 1/2, -1/2; 0, 0, 1/2, 1/2]

/-- All possibilities for the two word lengths and the two vertex exponents
at quantum degree four. Each vertex squares to zero (F 427–438, X 4030–4055). -/
theorem weight_two_cases {m n u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) (h : m + n + u + v = 2) :
    (m,n,u,v) ∈ [(2,0,0,0),(1,1,0,0),(0,2,0,0),(1,0,1,0),(1,0,0,1),
      (0,1,1,0),(0,1,0,1),(0,0,1,1)] := by
  have hm : m ≤ 2 := by omega
  have hn : n ≤ 2 := by omega
  interval_cases m <;> interval_cases n <;> interval_cases u <;> interval_cases v <;>
    first | decide | omega

omit [CharZero k] in
/-- The matrix columns are the signed row faces acting in the two actual
vertex dot rings. The front contribution at (1,1) has the totalization
minus sign (F 427–438, X 4030–4055). -/
theorem second_faces (a b c : k) :
    let u : DualNumber k := TrivSqZeroExt.inr 1
    let scalar (t : k) : DualNumber k × DualNumber k := (TrivSqZeroExt.inl t, 0)
    let face := Spikes.PantsCuts.rowFace u
    let left := face 1 (scalar a) - face (-1) (scalar b)
    let right := face (-1) (scalar b) + face 1 (scalar c)
    (second k).mulVec ![a,b,c] = ![left.1.snd, left.2.fst, right.1.snd, right.2.fst] := by
  ext i; fin_cases i <;>
    simp [second, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Spikes.PantsCuts.rowFace, sub_eq_add_neg]

omit [CharZero k] in
/-- The length-one end faces act on u and v by multiplication by u-v.
The coefficient left at the vertex is that of uv (F 427–438, X 4030–4055). -/
theorem first_faces (x y z w : k) :
    let u : DualNumber k := TrivSqZeroExt.inr 1
    let dots (a b : k) : DualNumber k × DualNumber k := (TrivSqZeroExt.inr a, TrivSqZeroExt.inl b)
    let face := Spikes.PantsCuts.rowFace u (-1)
    (first k).mulVec ![x,y,z,w] = ![(face (dots x y)).2.snd + (face (dots z w)).2.snd] := by
  ext i; fin_cases i
  simp [first, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Spikes.PantsCuts.rowFace]
  ring

/-- Both boundaries and the contraction on the entire cut slice, in
degrees zero, minus one and minus two (F 254–266, 427–438). -/
theorem contraction :
    first k * second k = 0 ∧ first k * liftVertex k = 1 ∧
    second k * liftEdge k + liftVertex k * first k = 1 ∧ liftEdge k * second k = 1 := by
  constructor <;> repeat' apply And.intro
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [first, second, liftVertex, liftEdge, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.one_apply]

end ExoticS4.PantsCuffMovie.CutFour
