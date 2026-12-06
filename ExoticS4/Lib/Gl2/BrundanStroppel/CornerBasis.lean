module

public import ExoticS4.Lib.Gl2.BrundanStroppel.CanonicalCups
public import ExoticS4.Lib.Gl2.BrundanStroppel.ClosedDiagrams
public import ExoticS4.Lib.Gl2.BrundanStroppel.DiagonalProduct

/-!
# Diagram coordinates on reduced matching Homs

The basis of the all-cup corner is the actual dotted basis of the reduced arc Hom,
indexed by middle weights through the circle orientations of X 3984–3996.
-/

public noncomputable section

namespace ExoticS4.Gl2.BrundanStroppel

open CategoryTheory Equiv

variable {m : ℕ}

/-- The canonical cups of an all-cup weight recover its matching diagram. -/
def matchingDiagramEquiv (a b : Matching m) :
    HomDiagram (.ofMatching a) (.ofMatching b) ≃ ExtendedHomDiagram (cupWeight a) (cupWeight b) :=
  Equiv.cast (by rw [ExtendedHomDiagram, cups_cupWeight, cups_cupWeight])

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (r : Matching m) (a b : Matching m)

/-- The basis labels of the reduced matching Hom, interpreted in the extended diagram space
(Brundan–Stroppel I, (6.7)–(6.8), X 3984–3996). -/
def cornerDiagramEquiv :
    Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm))) ≃
      ExtendedHomDiagram (cupWeight a) (cupWeight b) :=
  ((Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
      (Matching.toArc_perm a b P k r))).trans (Matching.cyclesEvenPermEquiv a b)).finsetCongr |>.trans
    ((closedDiagramEquiv a b).trans (matchingDiagramEquiv a b))

/-- Reindex the genuine reduced matching Hom basis by the extended block's oriented diagrams.
No choice of a linear basis is made in the comparison (X 3984–3996). -/
def cornerBasis (hT : Transcendental k P.teeVal) :
    Module.Basis (ExtendedHomDiagram (cupWeight a) (cupWeight b)) k
      ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
        (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r b)) :=
  (Arc₀.dotted₀Basis hT (Matching.toArc P k r a) (Matching.toArc P k r b)).reindex
    (cornerDiagramEquiv (P := P) (k := k) r a b)

open Classical in
/-- The diagonal corner product agrees with surgery on the marked small circles.
A repeated clockwise circle vanishes, and otherwise the resulting diagram is
clockwise on the union (X 3992–3996). -/
theorem cornerBasis_end_comp (hT : Transcendental k P.teeVal)
    (S U : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r a).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    let label := cornerDiagramEquiv (P := P) (k := k) r a a
    cornerBasis r a a hT (label S) ≫ cornerBasis r a a hT (label U) =
      if Disjoint S U then cornerBasis r a a hT (label (S ∪ U)) else 0 := by
  dsimp only
  simpa only [cornerBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    Arc₀.dotted₀Basis, Module.Basis.mk_apply] using
    Arc₀.dotted₀_end_comp hT (Matching.toArc P k r a) S U

end ExoticS4.Gl2.BrundanStroppel
