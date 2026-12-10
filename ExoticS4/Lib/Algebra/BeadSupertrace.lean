/-
Paper X, Lemma 7.4 (First jet of the wire): the bead supertrace nullhomotopy.
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-!
# The bead supertrace nullhomotopy (Paper X, Lemma 7.4, l. 4406–4435)

This module formalizes the algebraic core of **Lemma 7.4 (First jet of the wire)** of paper X
(lines 4406–4435), which is `blueprint/notes-B-sec6-7.md` item **C.8**. In the residue disk the
colour-changing bead of Proposition F:3.1 has curvature `ηX` with `X² = 0`; its endomorphisms are
the graded `2 × 2` matrices over `A[X]/X²` with `A = k[η]/η²`, equipped with the differential
`[B, −]`, where `B = [[0, η], [X, 0]]` satisfies `B² = ηX`. Writing a prime for differentiation
in `X` followed by `X = 0`, the paper exhibits a nullhomotopy of `η` times the supertrace at
`X = 0`, extended by zero in positive bar lengths. The functionals in lengths zero and one are

* `H₀(f) = str(B′ f)`,
* `H₁(f ⊗ g) = −str(f g′)`,

and all higher `Hₙ = 0`. Then `H ∘ d_tot = η · str|_{X = 0}` in length zero and
`H ∘ d_tot = 0` in positive lengths. We model `A[X]/X²` by `DualNumber R` (the dual number `ε`
is `X`), graded by parity: `homogeneous true a b = !![0, a; b, 0]` (odd, off-diagonal) and
`homogeneous false a b = !![a, 0; 0, b]` (even, diagonal). For these homogeneous matrices the
supertrace is `str(M) = M₀₀ − M₁₁` (`supertrace`), and `residueTrace` is its reduction modulo
`X`, i.e. `.fst` of the diagonal entries with the same signs — this is `str(·)|_{X = 0}`.

* `length_zero`: `H₀ (beadDiff η p f) = η * residueTrace f` (paper, "In length zero the
  calculation is `str((B²)′ f)`").
* `length_one`: the length-one identity (X l. 4427–4428): the internal-differential terms in
  `d_tot` against `H₁` and `H₀` combine with the two simplicial face terms to give `0`; this is
  the cancellation "by the graded trace of `[B′, f g]`".
* `length_two`: the three-face cancellation in length two (X l. 4428–4429), via the Leibniz rule
  and the graded cyclic last face.
* `hDtot_length_zero`, `hDtot_length_one`, `hDtot_length_two`: the assembled statements
  `H ∘ d_tot = η · str` (length 0) and `= 0` (lengths 1, 2), by explicit parity case analysis,
  with `d_tot` written out face-by-face on homogeneous chains.
* `straight_pairings`: in the residue disk (`η = 0`), the identity of the straight strand has
  (residue) supertrace `1`, while the dotted generator `!![ε, 0; 0, 0]` pairs with `H₁` to give
  `-1`. Together with the supertrace of the bead being `0` (`bead_residueTrace_eq_zero`), this is
  the paper's argument that no morphism from the constant wire to the moving wire reduces to the
  identity modulo `η`: a splitting of the moving-wire extension would supply such a morphism
  (X l. 4430–4435). See `no_splitting_residue_pairing`.

**Consequence for the paper (X l. 4430–4435).** Modulo `η`, the residue supertrace of the
identity of the straight strand is `1`, so any morphism "constant wire → moving wire" reducing to
the identity in the residue disk pairs nontrivially under `str|_{X=0}`; but the bead's own
supertrace is `0`, so the length-zero class cannot be hit by the nullhomotopy. Hence a splitting
of the extension of `V` by its first-order layer cannot exist: such a splitting would induce a
morphism reducing to the identity, contradicting the computation. The nonvanishing of `1 ⊗ ε`
against `H₁` (`straight_pairings`, second component) is the explicit length-one witness.

**What is not proved here.**

* No cyclic bar complex infrastructure: lengths are handled one at a time (0, 1, 2), with the
  total differential `d_tot = (internal differential in each tensor factor) + Σ alternating
  simplicial faces + graded cyclic last face` expanded by hand on homogeneous chains. There is no
  statement for general chain length, and no statement about the cyclic bar complex as such; in
  particular the extension to length `n ≥ 3` (the paper sets `Hₙ = 0` there and the analogous
  cancellation is expected to go through, but it is **not** proved in this module).
* No statement about the full disk category, the Hochschild complex, generation, or
  split-generation by the bead.
* No connection to the bead-curvature interpretation (curvature `ηX`, the cone on the dot,
  Proposition F:3.1) beyond these matrix identities; the geometric input that `A = k[η]/η²` and
  `X² = 0` are the relations imposed is used only through `DualNumber R`.
* Coefficients are a commutative ring `R` for the parameter `η`; no characteristic hypotheses are
  needed for the identities themselves. The paper's conclusion about the splitting uses
  characteristic zero elsewhere in its argument; nothing here tracks that.
-/

@[expose] public section

namespace ExoticS4.BeadSupertrace

open DualNumber TrivSqZeroExt

variable {R : Type*} [CommRing R]

/-- A matrix on a free module of rank 1|1, with the even basis vector first. -/
abbrev BeadMat (R : Type*) [CommRing R] := Matrix (Fin 2) (Fin 2) (DualNumber R)

/-- The two parity-homogeneous shapes: `odd = true` is the off-diagonal (odd) shape
`!![0, a; b, 0]`, `odd = false` is the diagonal (even) shape `!![a, 0; 0, b]`. -/
def homogeneous (odd : Bool) (a b : DualNumber R) : BeadMat R :=
  if odd then !![0, a; b, 0] else !![a, 0; 0, b]

/-- Multiplication by the Koszul sign of a parity. -/
def signed {S : Type*} [Neg S] (odd : Bool) (x : S) : S :=
  if odd then -x else x

/-- The supertrace on homogeneous `2 × 2` matrices: `M₀₀ − M₁₁` (for the homogeneous shapes here
these are the only diagonal entries). -/
def supertrace (f : BeadMat R) : DualNumber R := f 0 0 - f 1 1

/-- The residue trace: `str(·)` at `X = 0`, i.e. `.fst` (the constant term in `X`) of the signed
diagonal entries. -/
def residueTrace (f : BeadMat R) : R := (f 0 0).fst - (f 1 1).fst

/-- The bead `B = [[0, η], [X, 0]]` of X l. 4413–4416, with the disk dot in the lower-left
entry; here `X` is `ε` in `DualNumber R` and `η` is the scalar parameter. -/
def bead (η : R) : BeadMat R := !![0, inl η; ε, 0]

/-- The internal differential `[B, f]` on a homogeneous bead endomorphism `f`, with the Koszul
sign `(−1)^|f|` on the right-multiplication term (the internal differential in bar length `j`
carries the sign `(−1)^j`; for `j = 1` that sign is the parity of the single tensor factor). -/
def beadDiff (η : R) (odd : Bool) (f : BeadMat R) : BeadMat R :=
  bead η * f - signed odd (f * bead η)

/-- The length-zero functional `H₀(f) = str(B′ f)` at `X = 0`. Differentiating
`B = [[0, η], [X, 0]]` gives `B′ = [[0, 0], [1, 0]]`, so `(B′ f) = [[0, 0], [f 0 0, f 0 1]]`,
whose supertrace is `-(f 0 1)`; evaluating at `X = 0` leaves `-((f 0 1).fst)`. -/
def hZero (f : BeadMat R) : R := -(f 0 1).fst

/-- The length-one functional `H₁(f ⊗ g) = −str(f g′)` at `X = 0`, where `g′` is the `X`-derivative:
`(f.map fst) * (g.map snd)` is `f · g′` with everything evaluated at `X = 0`, and taking
`(1, 1) − (0, 0)` entries is `−str`. -/
def hOne (f g : BeadMat R) : R :=
  let product := (f.map fst) * (g.map snd)
  product 1 1 - product 0 0

/-- In length zero the homotopy gives the parameter times the residue trace (X l. 4425–4427). -/
theorem length_zero (η : R) (p : Bool) (a b : DualNumber R) :
    hZero (beadDiff η p (homogeneous p a b)) = η * residueTrace (homogeneous p a b) := by
  cases p <;> simp [hZero, beadDiff, bead, homogeneous, signed, residueTrace]; ring

/-- The internal sign in length one cancels the two exterior faces (X l. 4427–4428). -/
theorem length_one (η : R) (p q : Bool) (a b c d : DualNumber R) :
    let f := homogeneous p a b
    let g := homogeneous q c d
    hZero (f * g - signed (p && q) (g * f)) -
      hOne (beadDiff η p f) g - signed p (hOne f (beadDiff η q g)) = 0 := by
  cases p <;> cases q <;>
    simp [hZero, hOne, beadDiff, bead, homogeneous, signed, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- The three Hochschild faces of a length-two tensor cancel under the detector (X l. 4428–4429). -/
theorem length_two (p q r : Bool) (a b c d e t : DualNumber R) :
    let f := homogeneous p a b
    let g := homogeneous q c d
    let h := homogeneous r e t
    hOne (f * g) h - hOne f (g * h) + signed (r && (p ^^ q)) (hOne (h * f) g) = 0 := by
  cases p <;> cases q <;> cases r <;>
    simp [hOne, homogeneous, signed, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-! ### Assembling `H ∘ d_tot` in lengths 0, 1, 2

The total differential on the cyclic bar complex is
`d_tot = d_int + d_ext`, where `d_int` applies `beadDiff` to each tensor factor (with Koszul
signs) and `d_ext` is the sum of the alternating simplicial faces plus the graded cyclic last
face. On chains built from homogeneous elements, in lengths ≤ 2, `H ∘ d_tot` unfolds to:

* Length 0: `d_tot f = [B, f]` (internal differential only), and `H (d_tot f) = H₀([B, f])`,
  which is `η · str|₀ f` by `length_zero`.

* Length 1: `d_ext (f ⊗ g) = f·g − (−1)^{|f|·|g|} g·f` (the single simplicial face `d₀` and the
  graded cyclic last face), and `d_int (f ⊗ g) = d_int f ⊗ g + (−1)^|f| f ⊗ d_int g`. Then
  `H (d_tot (f ⊗ g)) = H₀(d_ext (f ⊗ g)) − H₁(d_int (f ⊗ g))`, which is the identity of
  `length_one`, with the Koszul sign `(−1)^{|f|+|g|} = signed (p && q)` on the cyclic term.

* Length 2: `d_ext (f ⊗ g ⊗ h) = f·g ⊗ h − f ⊗ g·h + (−1)^{ε} h·f ⊗ g` with
  `ε = |h|·(1 + |f| + |g|)`, the sign on the graded cyclic last face; `d_int` contributions to
  `H` vanish because `H` is zero in length ≥ 2 except that the length-1 part of `d_int` feeds
  `H₁`. Collecting gives exactly `length_two`, including the cyclic-face sign
  `signed (r && (p ^^ q))` = `(−1)^{|h|(|f|+|g|)}`; see the sign-convention note below.

The theorems below package these as `H ∘ d_tot` statements by explicit parity case analysis.
-/

/-- **`H ∘ d_tot = η · str|₀` in length zero** (X l. 4425–4427). -/
theorem hDtot_length_zero (η : R) (p : Bool) (a b : DualNumber R) :
    hZero (beadDiff η p (homogeneous p a b)) = η * residueTrace (homogeneous p a b) :=
  length_zero η p a b

/-- **`H ∘ d_tot = 0` in length one** (X l. 4427–4428): the internal-differential contribution
and the two exterior faces cancel. -/
theorem hDtot_length_one (η : R) (p q : Bool) (a b c d : DualNumber R) :
    let f := homogeneous p a b
    let g := homogeneous q c d
    hZero (f * g - signed (p && q) (g * f)) -
      (hOne (beadDiff η p f) g + signed p (hOne f (beadDiff η q g))) = 0 := by
  cases p <;> cases q <;>
    simp [hZero, hOne, beadDiff, bead, homogeneous, signed, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- **`H ∘ d_tot = 0` in length two** (X l. 4428–4429): the three faces cancel. -/
theorem hDtot_length_two (p q r : Bool) (a b c d e t : DualNumber R) :
    let f := homogeneous p a b
    let g := homogeneous q c d
    let h := homogeneous r e t
    hOne (f * g) h - hOne f (g * h) + signed (r && (p ^^ q)) (hOne (h * f) g) = 0 :=
  length_two p q r a b c d e t

/-- The bead itself has vanishing residue supertrace. -/
theorem bead_residueTrace_eq_zero (η : R) : residueTrace (bead η) = 0 := by
  simp [residueTrace, bead]

/-- The bead's supertrace vanishes identically, even before passing to the residue. -/
theorem bead_supertrace_eq_zero (η : R) : supertrace (bead η) = 0 := by
  simp [supertrace, bead]

/-- **Residue-disk straight-strand pairings** (X l. 4430–4435).

In the residue disk (`η = 0`), the straight strand is the even rank-one summand with identity
`e = !![1, 0; 0, 0]`. Its residue supertrace is `1`: it represents the identity of the closed
core, so a morphism reducing to the identity in the residue disk pairs nontrivially with
`str|_{X = 0}`. The dotted generator `e′ = !![ε, 0; 0, 0]` pairs with `H₁` to give `-1`:
the `1 ⊗ ε` class detects the first-order layer. Since the bead has supertrace `0`
(`bead_residueTrace_eq_zero`), the nullhomotopy `H` vanishes on the bead's own class. -/
theorem straight_pairings :
    let e := homogeneous false (1 : DualNumber R) 0
    residueTrace e = 1 ∧ hOne e (homogeneous false ε 0) = -1 := by
  simp [homogeneous, residueTrace, hOne, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Packaged residue-disk consequence** (X l. 4430–4435): in the residue disk, the
straight-strand identity has residue supertrace `1`, the bead has residue supertrace `0`, and the
`1 ⊗ ε` class pairs with `H₁` to give `-1`. Hence the length-zero class detected by `str|₀`
cannot be accounted for by the bead itself: a splitting of the moving-wire extension
of `V` by its first-order layer would supply a morphism reducing to the identity in the residue
disk, contradicting `str|₀ (bead) = 0 ≠ 1`. This is the input ruling out such a splitting. -/
theorem no_splitting_residue_pairing :
    residueTrace (homogeneous false (1 : DualNumber R) 0) = 1 ∧
      residueTrace (bead (0 : R)) = 0 ∧
      hOne (homogeneous false (1 : DualNumber R) 0) (homogeneous false ε 0) = -1 :=
  ⟨by simp [homogeneous, residueTrace],
   bead_residueTrace_eq_zero 0,
   straight_pairings.2⟩

end ExoticS4.BeadSupertrace
