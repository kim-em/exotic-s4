/-
The chain-level sweep-around reduction of Morrison–Walker–Wedrich, Section 3.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Basic

/-!
# The precise algebraic target for sweep-around

Morrison–Walker–Wedrich (arXiv:1907.12194), Theorem 1.1, compares the movie sweeping an
open strand all the way around a 1–1-tangle with the identity movie of its closure. In their
Section 3.2, equation (3.1), the front and back transfers both go from the right closure to
the left closure. The full loop is front followed by inverse back. Thus neither half is an
endomorphism, and a dimension-one Hom bound alone cannot establish the result with sign +1.

`TransferPair` records those endpoints and the three *specified* movies. `IdentityLaw` is the
honest chain-homotopy target. The algebraic implication of MWW Corollary 3.4 and the conjugacy
step in Proposition 3.2 are proved here. This is an interface for the geometric construction,
not a construction of a sweep movie: no instance asserts that arbitrary supplied movies are
sweeps. In particular, geometric 1–1-tangles, their two closures, the R1/R2/R3 clips of (3.1),
and the identification with a strand passing through infinity still have to be constructed.

Conventions are those of F lines 1272–1283: mirrored framed gl₂ complexes and the signed
Koszul tensor, with no quotient identifying a map with its negative. The use in F lines
1294–1302 requires independence of the ball presentations; planar movie functoriality alone
does not provide the spherical change-of-pole relation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.SweepAround

open CategoryTheory

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The typed endpoint data of MWW (3.1). A geometric realization must identify the supplied
movies with the front/back transfers and inverse back, rather than choose arbitrary maps. -/
structure TransferPair
    (Event : {C : Type} → Diagram P k C → Diagram P k C → Type*) where
  /-- The right closure of the 1–1-tangle; a closed diagram. -/
  right : Diagram P k Empty
  /-- The left closure of the same tangle; also a closed diagram. -/
  left : Diagram P k Empty
  /-- Move the closing strand in front of the tangle, from right to left. -/
  front : Movie Event right left
  /-- Move the closing strand behind the tangle, from right to left. -/
  back : Movie Event right left
  /-- The geometrically reversed back transfer. -/
  undoBack : Movie Event left right

namespace TransferPair

variable {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}

/-- The full spherical loop: front transfer followed by reversed back transfer (MWW §3.2). -/
def loop (S : TransferPair Event) : Movie Event S.right S.right := S.front.then S.undoBack

/-- The sign-sensitive target for a realized sweep movie: chain homotopy to +identity. -/
def IdentityLaw (S : TransferPair Event)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex)) :
    Prop := Cx.Homotopic (S.loop.map eventMap) (𝟙 S.right.complex)

/-- MWW Corollary 3.4, allowing any representatives homotopic to the normalized transfers.
Both hypotheses concern specified movies; the front/back comparison is not assumed silently. -/
theorem identityLaw_of_front_back (S : TransferPair Event)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    (hcompare : Cx.Homotopic (S.front.map eventMap) (S.back.map eventMap))
    (hcancel : Cx.Homotopic (S.back.map eventMap ≫ S.undoBack.map eventMap)
      (𝟙 S.right.complex)) : S.IdentityLaw eventMap :=
  (hcompare.comp_left (S.undoBack.map eventMap)).trans hcancel

end TransferPair

section Transport

variable {A : Type*} [Category A] [Preadditive A] {K L : Cx A}

/-- The algebraic part of MWW Proposition 3.2. The geometric conjugacy with an almost braid
closure is a separate hypothesis, as is the identity for that closure. -/
theorem identity_of_conjugacy (e : Cx.HEquiv K L) (s : K ⟶ K) (t : L ⟶ L)
    (hconjugacy : Cx.Homotopic s (e.hom ≫ t ≫ e.inv))
    (ht : Cx.Homotopic t (𝟙 L)) : Cx.Homotopic s (𝟙 K) := by
  exact hconjugacy.trans (((ht.comp_left e.inv).comp_right e.hom).trans
    (by simpa only [Category.id_comp] using e.hom_inv))

end Transport

end ExoticS4.Gl2.Tangle.SweepAround
