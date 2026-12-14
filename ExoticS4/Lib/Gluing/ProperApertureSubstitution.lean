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

/-- A strict input containment survives further substitutions, including an
unchanged enclosing ball (F 333–337). -/
theorem Proper.trans_le {a b c : Apertures o t} (hab : Proper a b) (hbc : b ≤ c) :
    Proper a c :=
  fun i ↦
    let ⟨j, hij⟩ := hab i
    let ⟨k, hjk⟩ := hbc j
    ⟨k, hjk.elim (fun he ↦ he ▸ hij) (fun hs ↦ hij.trans ((b.ball j).openInput_subset.trans hs))⟩

/-- A strict enclosing substitution keeps every contained input proper,
including an unchanged input of the preceding substitution (F 333–337). -/
theorem Proper.le_trans {a b c : Apertures o t} (hab : a ≤ b) (hbc : Proper b c) :
    Proper a c :=
  fun i ↦
    let ⟨j, hij⟩ := hab i
    let ⟨k, hjk⟩ := hbc j
    ⟨k, hij.elim (fun he ↦ he ▸ hjk) (fun hs ↦ hs.trans ((b.ball j).openInput_subset.trans hjk))⟩

/-- Proper substitutions compose by strict containment (F 333–337). -/
theorem Proper.trans {a b c : Apertures o t} (hab : Proper a b) (hbc : Proper b c) :
    Proper a c :=
  hab.trans_le hbc.le

/-- An unchanged ball is a unit leg of a substitution, even if other input
balls move. Disjointness prevents assigning it to a different enclosing ball
to obtain strict clearance (F 326–338). -/
theorem Proper.ne_ball {a b : Apertures o t} (h : Proper a b) (i : Fin a.n) (j : Fin b.n) :
    a.ball i ≠ b.ball j := by
  intro he
  obtain ⟨k, hk⟩ := h i
  rw [he] at hk
  by_cases hjk : j = k
  · subst k
    exact (b.ball j).closedInput_not_subset_own_openInput hk
  · have hc : (b.ball j).chart 0 ∈ (b.ball j).closedInput := ⟨0, by simp, rfl⟩
    exact Set.disjoint_left.mp (b.disjoint hjk) hc ((b.ball k).openInput_subset (hk hc))

/-- The singleton identity belongs to the formal unit part of the opening,
since its closed input meets the boundary of the same ball (F 326–338). -/
theorem not_proper_singleton_identity (a : CutTangle.Aperture o t) :
    ¬ Proper (.singleton a) (.singleton a) :=
  fun h ↦ h.ne_ball (0 : Fin 1) (0 : Fin 1) rfl

end ExoticS4.CutTangle.Apertures
