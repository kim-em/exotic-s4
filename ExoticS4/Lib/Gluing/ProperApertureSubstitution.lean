module

public import ExoticS4.Lib.Gluing.ApertureUnitObstruction

/-!
# Proper substitutions of marked apertures

The proper relation records strict clearance of each inner ball in its enclosing
ball. It is the part of the marked opening of a lifted link that can be tested
on positive geometric exteriors (F 313–338, 354–374).
-/

@[expose] public section

namespace ExoticS4.CutTangle.Apertures

variable {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
  {t : CutTangle cut T}

/-- Every fine input is in the interior of a coarse input (F 326–329). -/
def Proper (a b : Apertures o t) : Prop :=
  ∀ i, ∃ j, (a.ball i).closedInput ⊆ (b.ball j).openInput

/-- A proper substitution gives an arrow of the marked opening (F 354–374). -/
theorem Proper.le {a b : Apertures o t} (h : Proper a b) : a ≤ b :=
  fun i ↦ (h i).imp fun _ hs ↦ Or.inr hs

/-- Proper substitutions compose by strict containment (F 333–337). -/
theorem Proper.trans {a b c : Apertures o t} (hab : Proper a b) (hbc : Proper b c) :
    Proper a c :=
  fun i ↦
    let ⟨j, hij⟩ := hab i
    let ⟨k, hjk⟩ := hbc j
    ⟨k, hij.trans ((b.ball j).openInput_subset.trans hjk)⟩

/-- The singleton identity belongs to the formal unit part of the opening,
since its closed input meets the boundary of the same ball (F 326–338). -/
theorem not_proper_singleton_identity (a : CutTangle.Aperture o t) :
    ¬ Proper (.singleton a) (.singleton a) :=
  fun h ↦
    let ⟨_, hs⟩ := h (0 : Fin 1)
    a.closedInput_not_subset_own_openInput hs

end ExoticS4.CutTangle.Apertures
