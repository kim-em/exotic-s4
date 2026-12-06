module

public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Bool.Basic

/-!
# Reading winding on a rectilinear completed diagram

BHPW §§5.1–5.2, lines 1330–1360 and 1444–1492. A probe (x,y) denotes
the open cell with that southwest vertex. Its eastward ray misses every
vertex. At a vertical segment the difference of the two endpoint levels
counts an upward crossing as +1 and a downward crossing as −1.
-/

@[expose] public section
namespace ExoticS4.Gl2.Tangle.MovieMove.Grid

/-- Integer grid vertices; a probe denotes the center of the corresponding open cell. -/
abbrev Point := ℤ × ℤ

/-- The endpoint lies above the horizontal ray through the cell center. -/
def level (q y : ℤ) : ℤ := if q < y then 1 else 0

/-- Contribution to the eastward ray from an oriented grid segment. On a
horizontal segment both levels coincide. On a vertical segment the single
horizontal-coordinate test is shared by its two endpoints. -/
def edge (p a b : Point) : ℤ :=
  if p.1 < a.1 then level p.2 b.2 - level p.2 a.2 else 0

/-- Collinearity required for insertion of an extra vertex on a grid edge. -/
def SameLine (a m b : Point) : Prop :=
  (a.1 = m.1 ∧ m.1 = b.1) ∨ (a.2 = m.2 ∧ m.2 = b.2)

theorem edge_subdivide (p a m b : Point) (h : SameLine a m b) :
    edge p a m + edge p m b = edge p a b := by
  rcases h with ⟨h, _⟩ | ⟨h, h'⟩
  · simp only [edge, ← h]; split <;> omega
  · simp [edge, h, h']

theorem edge_translate (p a b t : Point) : edge (p+t) (a+t) (b+t) = edge p a b := by
  simp [edge, level]

/-- Signed intersection on an open polygonal path, before adding its final edge. -/
def path (p a : Point) : List Point → ℤ
  | [] => 0
  | b :: tail => edge p a b + path p b tail

theorem path_subdivide (p a x m y : Point) (pre post : List Point) (h : SameLine x m y) :
    path p a (pre ++ x :: m :: y :: post) = path p a (pre ++ x :: y :: post) := by
  induction pre generalizing a with
  | nil =>
    simp only [List.nil_append, path]
    rw [← add_assoc (edge p x m), edge_subdivide _ _ _ _ h]
  | cons z zs ih => simp only [List.cons_append, path, ih]

theorem path_translate (p a t : Point) (tail : List Point) :
    path (p+t) (a+t) (tail.map (· + t)) = path p a tail := by
  induction tail generalizing a with
  | nil => rfl
  | cons z zs ih => simp only [List.map_cons, path, edge_translate, ih]

/-- A closed outline begins at its base, visits the ordered corners, and
returns to its base. Rectilinearity is a decidable condition on those edges. -/
structure Outline where
  /-- First vertex in traversal order. -/
  base : Point
  /-- Other vertices in traversal order; the final edge back to base is implicit. -/
  corners : List Point
  deriving DecidableEq

/-- Enumerate lattice vertices of a rectilinear edge, excluding its final
vertex. The next edge starts there. -/
def unitVertices (a b : Point) : List Point :=
  if a.1 = b.1 then
    (List.range (b.2 - a.2).natAbs).map fun (n : ℕ) => (a.1, a.2 + (n : ℤ) * (b.2 - a.2).sign)
  else
    (List.range (b.1 - a.1).natAbs).map fun (n : ℕ) => (a.1 + (n : ℤ) * (b.1 - a.1).sign, a.2)

/-- Full cyclic walk as unit grid edges, together with the ordinary
axis-alignment and nonzero-length checks. -/
def Outline.edges (o : Outline) : List (Point × Point) :=
  (o.base :: o.corners).zip (o.corners ++ [o.base])

/-- For a simple lattice polygon each unit vertex occurs exactly once.
Crossings and overlaps of axis-aligned edges occur at lattice vertices. -/
def Outline.simple (o : Outline) : Bool :=
  let steps := o.edges.flatMap fun e => unitVertices e.1 e.2
  decide (4 ≤ steps.length ∧ steps.Nodup) &&
    o.edges.all fun e => decide (e.1 ≠ e.2 ∧ (e.1.1 = e.2.1 ∨ e.1.2 = e.2.2))

/-- The signed ray count for a closed polygon. -/
def Outline.winding (o : Outline) (p : Point) : ℤ := path p o.base (o.corners ++ [o.base])

/-- For a simple completed loop the cells on the inside have nonzero winding. -/
def Outline.inside (o : Outline) (p : Point) : Bool := decide (o.winding p ≠ 0)

/-- Placing the entire outline at another grid origin. -/
def Outline.translate (o : Outline) (t : Point) : Outline :=
  ⟨o.base+t, o.corners.map (· + t)⟩

@[simp] theorem Outline.winding_translate (o : Outline) (t p : Point) :
    (o.translate t).winding (p+t) = o.winding p := by
  simpa only [Outline.winding, Outline.translate, List.map_append, List.map_cons, List.map_nil]
    using path_translate p o.base t (o.corners ++ [o.base])

@[simp] theorem Outline.inside_translate (o : Outline) (t p : Point) :
    (o.translate t).inside (p+t) = o.inside p := by simp [inside]

/-- Splitting an edge anywhere in a closed outline preserves the readout
at every cell, including cells on either side of the split. -/
theorem winding_subdivide (a x m y p : Point) (pre post : List Point) (h : SameLine x m y) :
    (Outline.mk a (pre ++ x :: m :: y :: post)).winding p =
      (Outline.mk a (pre ++ x :: y :: post)).winding p := by
  simpa [Outline.winding, List.append_assoc] using path_subdivide p a x m y pre (post ++ [a]) h

private theorem path_add_last (p start a b : Point) (pre : List Point) :
    path p start (pre ++ [a,b]) = path p start (pre ++ [a]) + edge p a b := by
  induction pre generalizing start with
  | nil => simp [path]
  | cons z zs ih => simp [path, ih, add_assoc]

/-- Changing the initial vertex of a closed contour preserves winding.
Together with subdivision this permits marking any unit segment on its boundary. -/
theorem winding_rotate (a b p : Point) (rest : List Point) :
    (Outline.mk a (b :: rest)).winding p = (Outline.mk b (rest ++ [a])).winding p := by
  simp [Outline.winding, path, List.append_assoc, path_add_last, add_comm]

/-- Subdivision of the closing edge also preserves winding. -/
theorem winding_close_subdivide (a x m p : Point) (pre : List Point) (h : SameLine x m a) :
    (Outline.mk a (pre ++ [x, m])).winding p = (Outline.mk a (pre ++ [x])).winding p := by
  simpa [Outline.winding, List.append_assoc] using path_subdivide p a x m a pre [] h

/-- Subdividing the initial edge keeps exactly the same basepoint. -/
theorem winding_first_subdivide (a m b p : Point) (post : List Point) (h : SameLine a m b) :
    (Outline.mk a (m :: b :: post)).winding p = (Outline.mk a (b :: post)).winding p := by
  simp only [Outline.winding, List.cons_append, path, ← add_assoc, edge_subdivide _ _ _ _ h]

/-- Cardinal directions of the distinguished oriented unit edge of a red loop. -/
inductive Direction | east | north | west | south deriving DecidableEq

/-- Unit displacement of the actual reference edge. -/
def Direction.step : Direction → Point
  | .east => (1, 0) | .north => (0, 1) | .west => (-1, 0) | .south => (0, -1)

/-- Southwest corner of the cell immediately to the left of the directed edge. -/
def Direction.left : Direction → Point
  | .east => (0, 0) | .north => (-1, 0) | .west => (-1, -1) | .south => (0, -1)

/-- A red loop with a distinguished unit edge on its actual contour. The
reference may be solid or dashed; its survival is measured in the input slice. -/
structure Red where
  /-- Initial vertex of the marked edge. -/
  start : Point
  /-- Direction of the marked edge, in the red orientation. -/
  dir : Direction
  /-- Remaining corners after traversing the marked unit edge. -/
  rest : List Point
  deriving DecidableEq

/-- Traverse the marked edge and remaining corners, then close. -/
def Red.outline (r : Red) : Outline := ⟨r.start, (r.start + r.dir.step) :: r.rest⟩

/-- The open cell on the oriented left of the chosen reference. -/
def Red.sample (r : Red) : Point := r.start + r.dir.left

/-- Translate all vertices, including the distinguished red arc. -/
def Red.translate (r : Red) (t : Point) : Red := ⟨r.start + t, r.dir, r.rest.map (· + t)⟩

@[simp] theorem Red.translate_outline (r : Red) (t : Point) :
    (r.translate t).outline = r.outline.translate t := by
  simp [translate, outline, Outline.translate, add_right_comm]

@[simp] theorem Red.translate_sample (r : Red) (t : Point) :
    (r.translate t).sample = r.sample + t := by simp [translate, sample, add_right_comm]

/-- Direct parity of all surrounding loops. The traversal order is immaterial. -/
def dark : List Outline → Point → Bool
  | [], _ => false
  | o :: os, p => o.inside p ^^ dark os p

theorem dark_translate (os : List Outline) (t p : Point) :
    dark (os.map (·.translate t)) (p+t) = dark os p := by
  induction os <;> simp [dark, *]

theorem dark_perm {os os' : List Outline} (h : os.Perm os') (p : Point) :
    dark os p = dark os' p := by
  induction h <;> simp_all [dark, Bool.xor_left_comm]

end ExoticS4.Gl2.Tangle.MovieMove.Grid
