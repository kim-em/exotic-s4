module

public import ExoticS4.Paper.Characters.DoubleTwistGenericRepresentation

/-!
# Zone and cycle functions on the opened residue pin

The trace list uses the free-pair and common link/companion traces of the two
bars, and all prescribed powers of the four shared meridians. All functions can
be kept on the same slice from X l.1507–1511 and l.1523–1545.
-/

@[expose] public section

namespace ExoticS4.Characters.Marking

/-- The six zone test functions of X l.1529–1545, ordered by bar and then by
free pair, link and companion. The link word and the companion meridian
have the same trace because they read the same glued matrix. -/
def pinZoneTraceSq {A : Type*} [CommRing A] (free common : Fin 2 → A) : Fin 6 → A :=
  ![free 0 ^ 2, common 0 ^ 2, common 0 ^ 2, free 1 ^ 2, common 1 ^ 2, common 1 ^ 2]

/-- Add the cycle-edge traces of X l.1507–1511 to the zone tests. The indices of
`meridian` specify the two shared meridians of each of the two knot bars. -/
def pinResidueTraceSq {A ι : Type*} [CommRing A] (free common : Fin 2 → A)
    (meridian : Fin 4 → Matrix.SpecialLinearGroup (Fin 2) A)
    (cycle : ι → Fin 4) (power : ι → ℤ) : Fin 6 ⊕ ι → A :=
  Sum.elim (pinZoneTraceSq free common)
    (fun i ↦ SL2.tr (meridian (cycle i) ^ power i) ^ 2)

/-- Transcendence of the four selected zone traces and the shared meridians
suffices for every trace in the slice list (X l.1507–1511, 1529–1536). -/
theorem transcendental_pinResidueTraceSq {B A ι : Type*} [Field B] [NeZero (2 : B)]
    [CommRing A] [Algebra B A] {free common : Fin 2 → A}
    {meridian : Fin 4 → Matrix.SpecialLinearGroup (Fin 2) A} {cycle : ι → Fin 4} {power : ι → ℤ}
    (hfree : ∀ i, Transcendental B (free i)) (hcommon : ∀ i, Transcendental B (common i))
    (hmeridian : ∀ i, Transcendental B (SL2.tr (meridian i))) (hpower : ∀ i, power i ≠ 0) :
    ∀ i, Transcendental B (pinResidueTraceSq free common meridian cycle power i) := by
  intro i
  cases i with
  | inl i =>
    fin_cases i <;> first
      | exact (hfree _).pow (by decide)
      | exact (hcommon _).pow (by decide)
  | inr i =>
    exact (DoubleTwist.transcendental_tr_zpow (hmeridian (cycle i)) (hpower i)).pow (by decide)

end ExoticS4.Characters.Marking
