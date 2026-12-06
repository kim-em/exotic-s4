module

public import ExoticS4.Lib.Gluing.Theory
public import ExoticS4.Lib.Movie.LeeRelativeShell

/-!
# Relative grafts in a signed ball marking

A fixed-seam shell motion induces the same operation on the actual ordered
tensors of labels, using the ball marking on each resulting filling
(F l.1294–1306).
-/

@[expose] public noncomputable section

namespace ExoticS4.SignedBallMarking

open scoped TensorProduct

/-- The two ordered grafts in a relative spherical shell motion have the same
signed ball reading. The input tensors are assembled in the enumerations of
the two grafts themselves (F l.203–210, 1294–1306). -/
theorem ordered_graft_operation {k : Type} [Field k] {T : Gl2DiskTheory k}
    {U : CoherentDiskAlgebra k T} {L : LasagnaTheory k} (M : SignedBallMarking U L)
    {source target : FramedLink} {S S' : Movie.SphericalCobordism source target}
    {F : BallFilling L.algebra.H source} {D E : BallFilling L.algebra.H target}
    (h : S.Isotopic S') (hF : F.IsInUnitBall) (v : L.algebra.H source)
    (left : (S.labelled v).IsOrderedSubst S.inputIndex F D)
    (right : (S'.labelled v).IsOrderedSubst S'.inputIndex F E) :
    M.evaluator.toClosedDiskMovies.op D.geometry (⨂ₜ[k] i, M.label (D.link i) (D.label i)) =
      M.evaluator.toClosedDiskMovies.op E.geometry (⨂ₜ[k] i, M.label (E.link i) (E.label i)) := by
  rw [← M.ball_eq, ← M.ball_eq]
  exact congrArg (M.label target) (by
    simpa only [Units.val_one, Int.cast_one, one_smul] using
      L.algebra.ev_isotopic D E (h.ordered_graft L.algebra.grade hF left right))

end ExoticS4.SignedBallMarking
