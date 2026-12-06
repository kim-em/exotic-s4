module

public import ExoticS4.Paper.AnnularClosure
public import ExoticS4.Lib.Annular.OrientedCore
public import ExoticS4.Lib.Gl2.Tangle.Fibre

/-!
# The marked cut retains winding

Distinct annular windings have zero Hom cohomology (X l.1765, 3863–3866).
The planar sewing that erases the seam and the direction of a closed
component already identifies the two opposite one-core presentations.
-/

@[expose] public noncomputable section

namespace ExoticS4.AnnularComparison

open Gl2.Tangle

variable {k : Type} [Field k] {T : FunctorialGl2Theory k} {A : AnnularTheory k}

/-- Positive and negative single cores are distinct in every comparison that
retains winding and the rank of the degree-zero identity (X l.1765, 1786–1795). -/
theorem oppositeCores_ne (C : AnnularComparison T A) : A.core [true] ≠ A.core [false] := by
  intro heq
  have h := C.incompatible [true] [false] (by decide)
  rw [← heq] at h
  exact
    let S := (A.Ann.Hom (A.core [true]) (A.core [true])).Hdeg 0 0
    letI : Subsingleton ↥S := ⟨fun x y => Subtype.ext (h.elim x.val y.val)⟩
    Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k) (M := ↥S)).symm.trans
      ((A.end_rank 1).trans catalan_one))

/-- Any interpretation of the two directional cores through the reduced
planar sewing would identify them. The marked cut is required in Claim 4.0
(X l.1752–1765, 3863–3866). -/
theorem noCoreFactorizationThroughDisk (C : AnnularComparison T A)
    {R : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)] (P : Gl2.Pigments R)
    (readDisk : FoamCat₀ P k Empty → A.Ann.Obj) :
    ¬ ∀ W : List Bool, A.core W =
      readDisk ((FoamCat₀.reduce P k Empty).obj ((Annular.core W).diskShadow (P := P))) := by
  intro h
  exact C.oppositeCores_ne ((h [true]).trans (h [false]).symm)

end ExoticS4.AnnularComparison
