import ExoticS4.Paper.Manifold.KnotBarPantsIndexing

/-! # Oriented triangle sides for the C7 cuff coordinates

The positive leg direction is compared with the ordered edge endpoints of
X 1493–1496. The added triangle `(20, tip, new)` has the opposite orientation
to its displayed vertex order; all other displayed triangles have the same
orientation. This determines the two sides of every cuff globally.
-/

set_option maxRecDepth 16384

namespace ExoticS4.KnotBar.Pants

/-- Which displayed triangles have reversed cyclic orientation after subdivision
(X 1489–1504). -/
def faceReversed {n : ℕ} : Face n → Bool
  | .inl _ => false
  | .inr (_, t) => decide (t = 0)

/-- The positive planar leg is reversed relative to the ordered edge word
exactly when its initial endpoint is first, with the face orientation taken
into account (X 1493–1496). -/
def cuffSide {n : ℕ} (P : Face n) (r : Fin 3) : Bool :=
  xor (faceReversed P) (decide ((edge (pants P r)).1 = face P r))

/-- Original oriented cuff sides (X 1493–1496). -/
def Seed.cuffSide (P : Fin 52) (r : Fin 3) : Bool :=
  decide ((Seed.edge (Seed.pants P r)).1 = Seed.face P r)

/-- Original triangles away from the subdivided face retain their cuff sides
(X 1493–1504). -/
theorem cuffSide_old {n : ℕ} (P : Fin 52) (hP : P ≠ 51) (r : Fin 3) :
    cuffSide (n := n) (.inl P) r = Seed.cuffSide P r := by
  simp [cuffSide, faceReversed, pants, face, hP, edge, Seed.cuffSide]

/-- Cuff sides of the remaining central triangle (X 1500–1504). -/
theorem cuffSide_last (n : ℕ) (r : Fin 3) :
    cuffSide (n := n) (.inl 51) r = (![false, true, decide (n = 0)] : Fin 3 → Bool) r := by
  cases n <;> fin_cases r <;> simp [cuffSide, faceReversed, pants, face, side,
    edge, tip, Seed.edge]

/-- Cuff sides of the two new triangles (X 1500–1504). -/
theorem cuffSide_new {n : ℕ} (j : Fin n) (t : Fin 2) (r : Fin 3) :
    cuffSide (.inr (j,t)) r =
      (if t = 0 then ![decide (j.val = 0), false, true]
        else ![true, true, false] : Fin 3 → Bool) r := by
  by_cases hj : j.val = 0 <;> fin_cases t <;> fin_cases r <;>
    simp [cuffSide, faceReversed, pants, face, side, edge, tip, Seed.edge, hj]

/-- Angular choice on the first side of an original edge (X 1493–1496). -/
def Seed.edgeReversed (e : Fin 78) : Bool :=
  decide (∃ r : Fin 3, Seed.pants (Seed.incident e).1 r = e ∧
    (Seed.edge e).1 = Seed.face (Seed.incident e).1 r)

set_option maxHeartbeats 1600000 in
-- Check all 156 original oriented side incidences in the kernel.
/-- Finite orientation certificate: opposite incident triangles induce
opposite directions on their common side (X 1490–1496). -/
theorem Seed.cuffSide_eq_xor : ∀ P r,
    Seed.cuffSide P r = xor (Seed.edgeReversed (Seed.pants P r))
      (decide (P = (Seed.incident (Seed.pants P r)).2)) := by
  decide

/-- Angular choice on the first side of every refined edge (X 1493–1504). -/
def edgeReversed {n : ℕ} : Edge n → Bool
  | .inl e => Seed.edgeReversed e
  | .inr (_, t) => decide (t = 0)

/-- The oriented side differs from the incident-face order by one angular
choice per edge, on both adjacent pants (X 1490–1496). -/
theorem cuffSide_eq_xor {n : ℕ} (P : Face n) (r : Fin 3) :
    cuffSide P r = xor (edgeReversed (pants P r))
      (decide (P = (incident (pants P r)).2)) := by
  cases P with
  | inl P =>
    by_cases hP : P = 51
    · subst P
      cases n <;> fin_cases r <;> simp [cuffSide_last, pants, side, edgeReversed,
        incident, firstFace, nextFace, Seed.edgeReversed, Seed.incident, Seed.pants, Seed.edge,
        Seed.face, Fin.exists_fin_succ]
    · rw [cuffSide_old P hP r, Seed.cuffSide_eq_xor]
      by_cases h₆₅ : Seed.pants P r = 65
      · cases n <;> simp [pants, hP, incident, edgeReversed, h₆₅, Seed.incident, firstFace]
      · by_cases h₇₂ : Seed.pants P r = 72
        · cases n <;> simp [pants, hP, incident, edgeReversed, h₇₂, Seed.incident, firstFace]
        · simp [pants, hP, incident, edgeReversed, h₆₅, h₇₂]
  | inr p =>
    rcases p with ⟨j,t⟩
    rw [cuffSide_new]
    by_cases hj : j.val = 0 <;> fin_cases t <;> fin_cases r <;>
      simp [pants, side, hj, edgeReversed, incident, nextFace, firstFace,
        Seed.edgeReversed, Seed.incident, Seed.pants, Seed.face, Seed.edge,
        Fin.exists_fin_succ, Fin.ext_iff]
    all_goals split_ifs <;> simp_all [Fin.ext_iff] <;> omega

end ExoticS4.KnotBar.Pants
