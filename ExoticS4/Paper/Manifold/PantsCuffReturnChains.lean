module

public import Mathlib.Data.Finset.Card

/-!
# Two unordered dots on the auxiliary return torus

Use the one-vertex simplicial circle, with an n-simplex labeled by its
jump (zero for the constant simplex). A pair of points of its square
has four jump coordinates. Sorting the two points and discarding
diagonal and degenerate simplices gives normalized relative chains of
the symmetric square. Here is an integral top cycle, before further
exterior substitutions in F 354–368, 378–438. Geometric coordinates
of this fixed surface are in PantsCuffReturn.
-/

@[expose] public section

namespace ExoticS4.PantsCuffMovie.OtherCuff.ReturnChains

/-- Two unordered dot positions represented in lexicographic order (F 354–368). -/
abbrev Cell := (ℕ × ℕ) × (ℕ × ℕ)

/-- Jump coordinates of the two points on the two circles (F 354–368). -/
def jumps (w : Cell) : List ℕ := [w.1.1, w.1.2, w.2.1, w.2.2]

/-- A simultaneous degeneracy occurs exactly at an unused jump (F 354–368). -/
def nondeg (n : ℕ) (w : Cell) : Bool :=
  (List.range n).all fun i => (jumps w).contains (i+1)

/-- Four coordinates cannot support a nondegenerate incoming five-simplex
(F 354–368). -/
theorem dimension_bound {n : ℕ} {w : Cell} (hw : nondeg n w = true) : n ≤ 4 := by
  have inc : (Finset.range n).image (· + 1) ⊆ (jumps w).toFinset := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact List.mem_toFinset.mpr (List.contains_iff_mem.mp
      ((List.all_eq_true.mp hw) _ (by simpa using hi)))
  have bound := (Finset.card_le_card inc).trans (List.toFinset_card_le (l := jumps w))
  simpa [Finset.card_image_of_injective _ Nat.succ_injective, jumps] using bound

/-- Restriction of a circle jump along the face omitting vertex i (F 354–368). -/
def jumpFace (n i j : ℕ) : ℕ :=
  if j = 0 ∨ (i = 0 ∧ j = 1) ∨ (i = n ∧ j = n) then 0 else j - (if i < j then 1 else 0)

/-- The same face on both circles and both points (F 354–368). -/
def face (n i : ℕ) (w : Cell) : Cell :=
  let f (p : ℕ × ℕ) := (jumpFace n i p.1, jumpFace n i p.2)
  let a := f w.1
  let b := f w.2
  if a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) then (a,b) else (b,a)

/-- One copy of each (2,2)-shuffle of two oriented square top classes
after interchange of the two points (F 354–368). -/
def top : List (ℤ × Cell) :=
  [(1, ((1,2), (3,4))), (-1, ((1,2), (4,3))), (-1, ((1,3), (2,4))),
   (1, ((1,3), (4,2))), (1, ((1,4), (2,3))), (-1, ((1,4), (3,2))),
   (-1, ((2,1), (3,4))), (1, ((2,1), (4,3))), (-1, ((2,3), (4,1))),
   (1, ((2,4), (3,1))), (-1, ((3,1), (4,2))), (1, ((3,2), (4,1)))]

/-- Expand the normalized relative boundary without combining equal terms.
Both the collision locus and simultaneous degeneracies map to zero (F 354–368). -/
def faces (n : ℕ) (x : List (ℤ × Cell)) : List (ℤ × Cell) :=
  x.flatMap fun (c,w) => (List.range (n+1)).filterMap fun i =>
    let v := face n i w
    if v.1 ≠ v.2 ∧ nondeg (n-1) v then some (if i % 2 = 0 then c else -c, v) else none

/-- Coefficient of a particular normalized simplex (F 354–368). -/
def coeff (x : List (ℤ × Cell)) (w : Cell) : ℤ :=
  (x.map fun (c,v) => if v = w then c else 0).sum

private theorem coeff_else {x : List (ℤ × Cell)} {w : Cell} (h : w ∉ x.map Prod.snd) :
    coeff x w = 0 := by
  induction x with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c,v⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simpa [coeff, Ne.symm h.1] using ih h.2

/-- All twelve terms are genuine distinct-point nondegenerate top simplices
of the simplicial return torus (F 354–368). -/
theorem top_supported : top.all (fun (_,w) =>
    nondeg 4 w && (jumps w).all (· ≤ 4) && decide (w.1.1 < w.2.1)) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- Check the coefficients of every surviving signed face of the twelve top simplices.
/-- Every coefficient in the integral boundary cancels. The cycle has a
unit coefficient and there are no degree-five generators by dimension_bound
(F 354–368, 378–438). -/
theorem top_cycle : (∀ w, coeff (faces 4 top) w = 0) ∧ coeff top ((1,2),(3,4)) = 1 := by
  constructor
  · have check : ((faces 4 top).map Prod.snd).all (fun w => coeff (faces 4 top) w == 0) := by
      decide
    intro w
    by_cases h : w ∈ (faces 4 top).map Prod.snd
    · exact beq_iff_eq.mp (List.all_eq_true.mp check w h)
    · exact coeff_else h
  · decide

/-- Coefficient of the normalized longitude word. Degree one reads X[X],
degree two reads 1[X|X], and every other degree is zero (F 427–438). -/
def longitude (n : ℕ) (w : Cell) : ℤ :=
  let a := min w.1.1 w.2.1
  let b := max w.1.1 w.2.1
  if (n = 1 ∧ a = 0 ∧ b = 1) ∨ (n = 2 ∧ a = 1 ∧ b = 2) then 1 else 0

/-- Read the longitude in the entire sum of faces of one generator.
Quantum four has just one target generator in either nonzero degree (F 427–438). -/
def readBoundary (n : ℕ) (w : Cell) : ℤ :=
  ((faces n [(1,w)]).map (fun (c,v) => c * longitude (n-1) v)).sum

private def agrees (n : ℕ) (w : Cell) : Prop :=
  readBoundary n w = if n = 2 then 2 * longitude n w else 0

private instance (n : ℕ) (w : Cell) : Decidable (agrees n w) := inferInstanceAs
  (Decidable (readBoundary n w = if n = 2 then 2 * longitude n w else 0))

/-- Two-dot placement by longitude commutes with the differential for
every simplicial generator of the fixed torus. The target differential
is the meridian matrix identity longitude_faces (F 354–368, 427–438). -/
theorem longitude_chain (n : ℕ) (a b c d : Fin (n + 1)) :
    readBoundary n ((a,b),(c,d)) =
      if n = 2 then 2 * longitude n ((a,b),(c,d)) else 0 := by
  change agrees n ((a,b),(c,d))
  match n with
  | 0 => exact (by decide : ∀ a b c d : Fin 1, agrees 0 ((a,b),(c,d))) a b c d
  | 1 => exact (by decide : ∀ a b c d : Fin 2, agrees 1 ((a,b),(c,d))) a b c d
  | 2 => exact (by decide : ∀ a b c d : Fin 3, agrees 2 ((a,b),(c,d))) a b c d
  | 3 => exact (by decide : ∀ a b c d : Fin 4, agrees 3 ((a,b),(c,d))) a b c d
  | n+4 =>
    have high (v : Cell) : longitude (n+3) v = 0 := by simp [longitude]
    simp [agrees, readBoundary, high]

end ExoticS4.PantsCuffMovie.OtherCuff.ReturnChains
