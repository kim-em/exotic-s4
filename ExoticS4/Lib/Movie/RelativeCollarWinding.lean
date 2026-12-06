/-
The protected radial collar obstruction in the GM.4 pole-loop test (F l.596–598).
-/
module

public import ExoticS4.Lib.Movie.LinkTwist

/-!
# Normal winding through a protected collar

Read a proposed phase family on one fixed radial arc of the annulus. Its radius
would give a homotopy of time loops from the inner rotation to the stationary
outer frame if the full collar returned to its original framing at the end.
The winding obstruction pertains to frames on the fixed sheet.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

/-- A once-rotating input frame and a fixed exterior frame cannot close to the
original frame on the intervening fixed collar. The first variable of `F` is
radial and the second is the placement parameter (F l.596–598). -/
theorem no_closed_relativeCollar_rotation (F : C(unitInterval × unitInterval, Circle))
    (inner : ∀ t, F (0, t) = normalRotationLoop 1 t)
    (outer : ∀ t, F (1, t) = 1)
    (closed : ∀ r, F (r, 0) = F (r, 1)) : False :=
  (by decide : (1 : ℤ) ≠ 0) (normalRotationLoop_index_eq_of_homotopy 1 0 F inner
    (fun t => (outer t).trans (by simp [normalRotationLoop])) closed)

end ExoticS4.Movie
