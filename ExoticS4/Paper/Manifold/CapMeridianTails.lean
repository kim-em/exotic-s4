module

public import ExoticS4.Lib.Lasagna.CapExteriorConnected
public import ExoticS4.Paper.Manifold.CapExteriorMeridians

/-!
# Common basing paths for the four polygon meridians

Path connectedness of the cap exterior gives a tail from the first positive
meridian foot to each of the others. The free-basis statement of Theorem 2.2
requires a choice compatible with the marked polygon words (X 816–856).
-/

@[expose] public section

namespace ExoticS4.KnotBarSphere

variable {p₁ p₂ : ℕ} (K : KnotBarSphere p₁ p₂)

/-- Paths in the actual cap exterior from the foot of the first meridian to the other feet.
The tail at the common basepoint is constant. -/
noncomputable def capMeridianTail (i : Fin 4) : Path (K.capMeridianFoot 0) (K.capMeridianFoot i) :=
  letI := TorusCap.exterior_pathConnectedSpace K.cap K.cap_disjoint
  Fin.cases (Path.refl _) (fun j ↦ PathConnectedSpace.somePath _ (K.capMeridianFoot j.succ)) i

@[simp]
theorem capMeridianTail_zero : K.capMeridianTail 0 = Path.refl (K.capMeridianFoot 0) := rfl

/-- Each positive meridian transported to the common exterior basepoint along the chosen tails. -/
noncomputable def basedCapMeridian (i : Fin 4) : Path (K.capMeridianFoot 0) (K.capMeridianFoot 0) :=
  ((K.capMeridianTail i).trans (K.capMeridianLoop i)).trans (K.capMeridianTail i).symm

end ExoticS4.KnotBarSphere
