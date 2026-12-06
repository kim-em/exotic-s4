module

public import ExoticS4.Lib.Gl2.Tangle.Crossing
public import ExoticS4.Lib.Homological.DGCat.BarHigher
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The saddle and top-cap dot in the two-arrow slide

These are the one-wire matrices of the placed foams in `blueprint/spikes/T2.md`
(F 1323–1383, 2587–2596). Matrices act on columns. The three outgoing colours
label the top cap, bottom cup and through arc of the first turnback. We
deloop the circle in the target's first middle vertex by the cup and dotted cup.
-/

@[expose] public section

namespace ExoticS4.Spikes.T2

open ExoticS4.Gl2

variable {R : Type*} [CommRing R]

/-- Entry of the saddle between two open arcs (F 1222–1225, 1279–1282). -/
def saddle (P : Pigments R) (i j : Bool) : R := if i = j then P.r i else 0

/-- Dot on the arc of colour `i` (F 1196–1199). -/
abbrev dot [Invertible (2 : R)] (P : Pigments R) (i : Bool) : R := P.dot () (fun _ => i)

/-- Two successive opposite saddles add the two dots (F 1279–1282). -/
theorem saddle_sq [Invertible (2 : R)] (P : Pigments R) (i j : Bool) :
    saddle P i j ^ 2 = dot P i + dot P j := by
  by_cases h : i = j
  · simpa [saddle, h, two_mul] using (P.two_mul_dot_apply () (fun _ => j)).symm
  · simpa [saddle, h, Pigments.dot] using
      (P.dot_add_dot_apply_of_ne (p := false) (q := true)
        (σ := fun t => bif t then j else i) h).symm

section Matrices

variable [Invertible (2 : R)] (P : Pigments R) (x y z : Bool) (e : R)

local notation "a" => saddle P x y
local notation "b" => saddle P x z
local notation "c" => saddle P y z
local notation "X" => dot P x
local notation "Y" => dot P y
local notation "Z" => dot P z

/-- Differential of the common point braid on the through matching (F 1324–1327).
The sign on its second crossing at the initial vertex is `e`. -/
def braidD : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 0; a, 0, 0, 0; e * b, 0, 0, 0; 0, -e * c, a, 0]

/-- Differential with the front turnback placed before the braid (F 1346–1350).
Rows and columns are U, survivor, circle cup, circle dotted cup, D. -/
def beforeD : Matrix (Fin 5) (Fin 5) R :=
  !![0, 0, 0, 0, 0; c, 0, 0, 0, 0; e * Z, 0, 0, 0, 0;
     e, 0, 0, 0, 0; 0, -e * c, 1, Y, 0]

/-- Differential with the front turnback placed after the braid (F 1346–1350).
Rows and columns are U, circle cup, circle dotted cup, survivor, D. -/
def afterD : Matrix (Fin 5) (Fin 5) R :=
  !![0, 0, 0, 0, 0; X, 0, 0, 0, 0; 1, 0, 0, 0, 0;
     e * b, 0, 0, 0, 0; 0, -e, -e * Z, b, 0]

/-- The vertexwise saddle, before the point braid (F 1346–1352).
The source turnback cube has its circle at the second middle vertex. -/
def beforeSaddle : Matrix (Fin 5) (Fin 4) R :=
  !![b, 0, 0, 0; 0, b, 0, 0; 0, 0, X, 0; 0, 0, 1, 0; 0, 0, 0, a]

/-- The vertexwise saddle after the point braid (F 1346–1352). -/
def afterSaddle : Matrix (Fin 5) (Fin 4) R :=
  !![a, 0, 0, 0; 0, Y, 0, 0; 0, 1, 0, 0; 0, 0, c, 0; 0, 0, 0, c]

/-- R2 projection onto the flat matching before the braid (F 1272–1283).
The survivor coefficient includes the crossing-order interchange. -/
def projectBefore : Matrix (Fin 1) (Fin 5) R := !![0, -e, 0, c, 0]

/-- R2 inclusion from the flat matching after the braid (F 1272–1283). -/
def includeAfter : Matrix (Fin 5) (Fin 1) R := !![0; e * b; 0; 1; 0]

/-- MM15 homotopy on the saddle (F 1346–1354). -/
def saddleH : Matrix (Fin 5) (Fin 4) R :=
  !![0, 1, 0, 0; 0, 0, 0, -e * c; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The transported dual dot on the top cap after the braid (F 1213–1215).
In the circle summand this is minus the companion matrix of the dot relation. -/
def afterDot : Matrix (Fin 5) (Fin 5) R :=
  !![-X, 0, 0, 0, 0; 0, 0, -(X ^ 2), 0, 0; 0, -1, 0, 0, 0;
     0, 0, 0, -Z, 0; 0, 0, 0, 0, -Z]

/-- Negative reverse first saddle transports the dot on the through matching
from the incoming to the outgoing end of that strand (F 1346–1354). -/
def throughDotH : Matrix (Fin 4) (Fin 4) R :=
  !![0, -a, 0, 0; 0, 0, 0, 0; 0, 0, 0, -a; 0, 0, 0, 0]

/-- The cap-dot homotopy on the reduced source. Precompose with the before
projection for the full dot homotopy (F 1346–1354). -/
def capDotH : Matrix (Fin 5) (Fin 1) R := !![-e * b; 0; 0; 0; 0]

/-- Primitive of composite minus pasted homotopies (F 1355–1361).
The unique block from degree +1 to degree -1 is a signed saddle. -/
def primitive : Matrix (Fin 5) (Fin 4) R :=
  !![0, 0, 0, -e * c; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- All four placed MM15 equations together, including their circle blocks
(F 1346–1354). -/
theorem mm15 (he : e ^ 2 = 1) :
    afterD P x z e * saddleH P y z e + saddleH P y z e * braidD P x y z e =
      afterSaddle P x y z -
        includeAfter P x z e * projectBefore P y z e * beforeSaddle P x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [afterD, saddleH, braidD, afterSaddle, includeAfter,
    projectBefore, beforeSaddle]
  all_goals ring_nf
  · simp [he, saddle_sq, add_comm, add_left_comm]
  · by_cases h : y = z <;> simp [saddle, h]
  · simp [he]

/-- Dot on the incoming top cap acts by `X` before the braid. Its transported
action after the braid agrees up to this homotopy on the R2 inclusion
(F 1346–1354). Whisker on the right by `projectBefore` to recover the slide. -/
theorem cap_dot (he : e ^ 2 = 1) :
    afterD P x z e * capDotH P x z e =
      afterDot P x z * includeAfter P x z e - X • includeAfter P x z e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [afterD, capDotH, afterDot, includeAfter]
  ring_nf
  simp [he, saddle_sq, sub_eq_add_neg]

/-- Pulling the cap dot back along the saddle puts it on the first front
strand. Moving it across its crossing changes it to the dual dot (F 1213–1215). -/
theorem through_dot :
    braidD P x y z e * throughDotH P x y + throughDotH P x y * braidD P x y z e =
      -(X + Y) • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [braidD, throughDotH] <;> ring_nf
  all_goals try solve | simp [saddle_sq, sub_eq_add_neg]
  by_cases h : x = y <;> simp [saddle, h]

/-- Signed two-arrow equation for a saddle followed by the top-cap dot.
Evaluate the dotted saddle via the incoming strand, and paste via the outgoing
cap. Their difference is the Hom differential of the displayed degree -2
saddle (F 1334–1340, 1355–1361). -/
theorem bar_two (he : e ^ 2 = 1) :
    afterD P x z e * primitive P y z e - primitive P y z e * braidD P x y z e =
      (X • saddleH P y z e + afterSaddle P x y z * throughDotH P x y) -
        (afterDot P x z * saddleH P y z e +
          capDotH P x z e * projectBefore P y z e * beforeSaddle P x y z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [afterD, primitive, braidD, saddleH, afterSaddle,
    throughDotH, afterDot, capDotH, projectBefore, beforeSaddle] <;> ring_nf
  · simp only [he, saddle_sq]; ring
  all_goals by_cases h : y = z <;> simp [saddle, h, he, mul_comm]

/-- The R2 projection and inclusion used in the square are chain maps
to and from the flat matching (F 1272–1283, 1346–1350). -/
theorem flat_faces (he : e ^ 2 = 1) :
    projectBefore P y z e * beforeD P y z e = 0 ∧
      afterD P x z e * includeAfter P x z e = 0 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [beforeD, projectBefore, afterD, includeAfter] <;> ring_nf
  simp [he]

/-- Compatibility of the placed incoming saddle with the two signed cube
differentials (F 1279–1283, 1346–1352). -/
theorem before_saddle_chain :
    beforeD P y z e * beforeSaddle P x y z = beforeSaddle P x y z * braidD P x y z e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [beforeD, beforeSaddle, braidD] <;> ring_nf
  all_goals first
    | exact (saddle_sq ..).symm
    | cases x <;> cases y <;> cases z <;> simp [saddle, mul_right_comm]

/-- The outgoing dotted saddle is the saddle with the transported dot on its
incoming strand. This is the alternate factorization used by `bar_two`. -/
theorem after_dot_saddle : afterDot P x z * afterSaddle P x y z =
    (-Y) • afterSaddle P x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [afterDot, afterSaddle] <;> ring_nf
  all_goals try solve | cases x <;> cases y <;> cases z <;> simp [saddle, mul_comm]
  simpa only [pow_two, Pi.mul_apply, dot, Pigments.dot] using
    ((congrFun (P.dot_mul_dot ()) (fun _ => x)).trans
      (congrFun (P.dot_mul_dot ()) (fun _ => y)).symm)

end Matrices

section Foam

open CategoryTheory Gl2.Tangle

variable [Invertible (2 : R)] (P : Pigments R) (k : Type*) [CommRing k] [Algebra k R]

/-- The flat turnback in positions 1 and 2, in the three outgoing arc labels
(top 2, bottom 1, bottom 3). Its first two incoming ends are exchanged. -/
def turnback : Web (Fin 3) (Fin 3) := ⟨Equiv.swap 0 1, Function.Embedding.refl _⟩

/-- The final resolution of the point braid, obtained by adjoining the second
turnback, with stored quantum shift +1 (F 1279–1283). -/
abbrev lastResolution : FoamCat P k (Fin 3) := ⟨Fin 3, turnback.surgery 1 2, 1⟩

/-- The unique block of the degree -2 primitive as an actual lattice foam.
The sign changes when the negative crossing comes first. -/
noncomputable def primitiveFoam (negativeFirst : Bool) :
    lastResolution P k ⟶ (lastResolution P k).surgery 1 2 :=
  let f := (lastResolution P k).saddle (show (1 : Fin 3) ≠ 2 by decide)
  if negativeFirst then -f else f

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- The signed saddle lands in the initial target resolution with stored shift
-1 + 3. This is the quantum-3 summand of the Hom before shifting the inputs. -/
theorem primitiveFoam_target :
    (lastResolution P k).surgery 1 2 = (⟨Fin 3, turnback, 2⟩ : FoamCat P k (Fin 3)) := by
  simp [FoamCat.surgery, lastResolution, Web.surgery, turnback, ← mul_assoc]

/-- The entire colouring matrix of the lattice foam is diagonal with exactly
the primitive coefficient used in the two-arrow computation (F 1222–1225). -/
theorem primitiveFoam_val (negativeFirst : Bool) :
    (primitiveFoam P k negativeFirst).val = Matrix.diagonal (fun t : Fin 3 → Bool =>
      primitive P (t 1) (t 2) (if negativeFirst then 1 else -1) 0 3) := by
  cases negativeFirst <;> first
    | change Matrix.diagonal _ = _
    | change -(Matrix.diagonal _) = _; erw [Matrix.diagonal_neg]
  all_goals apply congrArg Matrix.diagonal
  all_goals funext t; by_cases h : t 1 = t 2 <;>
    simp [primitive, lastResolution, Web.Adm, turnback, saddle, Web.chi, h]

end Foam

section Bar

open DGCat DGCat.BarHigher

variable {k : Type} [CommRing k] {C : DGCat k} {L M N : C.LeftModule}

/-- The shifted bar word with its two actual object-labelled arrows
(F 1334–1337). -/
noncomputable def pair (L : C.LeftModule) {u v w : C.Obj}
    (g : (C.Hom v w).V) (s : (C.Hom u v).V) (x : (L.obj u).V) : (barT L 2 w).V :=
  barGen C (barT L 1) w v g (barGen C (barT L 0) v u s x)

set_option backward.isDefEq.respectTransparency false in
/-- The two-wire paste retains the product of the length-one homotopies.
Both signs have been converted to the shifted bar convention (F 1355–1361). -/
theorem subst_pair (outer : Operations M N) (inner : Operations L M) {u v w : C.Obj}
    (g : (C.Hom v w).V) (s : (C.Hom u v).V) (x : (L.obj u).V) :
    subst outer inner 2 w (pair L g s x) =
      outer 0 w (inner 2 w (pair L g s x)) +
      outer 1 w (barGen C (barT M 0) w v g (inner 1 v (barGen C (barT L 0) v u s x))) +
      outer 2 w (pair M g s (inner 0 u x)) := by
  simp only [subst, pair, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    LinearMap.add_apply, LinearMap.comp_apply, entry_gen, entry_zero]
  rfl

end Bar
end ExoticS4.Spikes.T2
