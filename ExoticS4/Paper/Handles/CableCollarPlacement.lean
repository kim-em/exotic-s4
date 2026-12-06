/-
Compatibility of collar placement with the pointed cable trace.
X l.5871–5898 and 5988–5994.
-/
module

public import ExoticS4.Paper.Handles.CleavedCable
public import ExoticS4.Lib.Strict.TwistedTracePlacement

/-!
# The pointed return under collar placement

The pointed cable sewing uses a length-zero arrow. Placing another marked
return beside it gives the pointed return at the joint collar placement.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Handles

open DGCat Strict TensorProduct

variable {k : Type} [Field k] {L D E : DGCat k}

/-- On the two marked length-zero arrows, the normalized collar placement
agrees with the point used by the cleaved cable unit (X l.5872–5892, 5988–5994). -/
theorem cableTracePoint_placement
    (Φ : DGFunctor L L) (T : DGFunctor D D) (U : DGFunctor E E)
    (F : DGFunctor (L.tensor D) E)
    (η : (F.compFunctor (Φ.tensor T)).NatQuasiIso (U.compFunctor F))
    (b : L.Obj) (e : D.Obj) (v : (L.Hom b (Φ.obj b)).V) (β : (D.Hom e (T.obj e)).V) :
    (Trace.equivariantPlacement Φ T F U η).f
      (cableTracePoint Φ b v ⊗ₜ[k] cableTracePoint T e β) =
      cableTracePoint U (F.obj (b, e))
        (E.compL (F.obj (b, e)) (F.obj (Φ.obj b, T.obj e)) (U.obj (F.obj (b, e)))
          (η.η (b, e)) ((F.map (b, e) (Φ.obj b, T.obj e)).f (v ⊗ₜ[k] β))) :=
  Trace.equivariantPlacement_insertZero Φ T F U η b e v β

end ExoticS4.Handles
