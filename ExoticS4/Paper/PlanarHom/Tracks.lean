import ExoticS4.Paper.PlanarHom.CutWords

/-!
# Track-respecting matchings are chosen track by track (paper X, lines 4062-4067, 4115-4117)

In the proof of Proposition 7.2 of "Exotic four-spheres detected by Khovanov homology" the
subcomplex `A` of the cut complex is spanned by the words all of whose matchings pair feet in the
same track.  The paper says (lines 4062-4067):

> Otherwise its matchings can be chosen track by track.  In one layer a passage is a single
> contiguous block.  Tracks common to the two levels appear in opposite orders on the two parts
> of the bent boundary, and a track confined to one level contributes only one block.  Thus two
> track labels never interleave around the boundary, and the union of the chosen planar
> matchings is planar.

and uses it at lines 4115-4117: "The arc category on track-respecting matchings at an edge is
the tensor product of the separate track arc categories."  This file proves the combinatorics:

* `nonInterleaving_of_monotone_antitone`: if the track labels are weakly increasing on the first
  part of the bent boundary and weakly decreasing on the second (for some linear order on
  tracks), then two labels never interleave;
* `nest_of_trackwise`: for non-interleaving labels, a label-preserving involution that is
  crossingless within each track is crossingless;
* `trackwiseEquiv`: hence track-respecting crossingless matchings are the same as families of
  crossingless matchings of the feet of each track;
* `Spine.respects_iff_track`: the labels in question, for the spine model of `CutWords.lean`.

The hypothesis of the first item, that the order of two tracks across an edge is the same on the
two levels, is the topological input (disjoint normal curves with different edge sequences cross
an edge in the order determined by where the sequences diverge); it is not proved here.
-/

namespace ExoticS4.PlanarHom

variable {T : Type*} {k : ℕ}

/-- Two labels never interleave along the boundary: there are no positions `a < b < c < d`
labelled `s, t, s, t` with `s ≠ t` (paper line 4066). -/
def NonInterleaving (τ : Fin k → T) : Prop :=
  ∀ a b c d : Fin k, a < b → b < c → c < d → τ a = τ c → τ b = τ d → τ a = τ b

/-- **Track labels never interleave** (paper lines 4063-4066).  If the labels are weakly
increasing on the positions before `p` (the first level) and weakly decreasing from `p` on (the
second level, read in the bent order), no two labels interleave. -/
theorem nonInterleaving_of_monotone_antitone [LinearOrder T] (τ : Fin k → T) (p : ℕ)
    (h1 : ∀ i j : Fin k, i ≤ j → j.val < p → τ i ≤ τ j)
    (h2 : ∀ i j : Fin k, i ≤ j → p ≤ i.val → τ j ≤ τ i) : NonInterleaving τ := by
  intro a b c d hab hbc hcd hac hbd
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `τ c < τ b` with `b < c`, so `c` is on the second part; then `τ d ≤ τ c`
    by_cases hc : c.val < p
    · exact absurd (h1 b c hbc.le hc) (not_le.2 (hac ▸ hlt))
    · exact absurd (h2 c d hcd.le (not_lt.1 hc)) (not_le.2 (hbd ▸ hac ▸ hlt))
  · by_cases hb : b.val < p
    · exact absurd (h1 a b hab.le hb) (not_le.2 hgt)
    · exact absurd (h2 b c hbc.le (not_lt.1 hb)) (not_le.2 (hac ▸ hgt))

/-- **The union of the chosen planar matchings is planar** (paper lines 4066-4067).  For
non-interleaving labels, a label-preserving involution that is crossingless within each label
class is crossingless. -/
theorem nest_of_trackwise {τ : Fin k → T} (hτ : NonInterleaving τ) (m : Fin k → Fin k)
    (hpres : ∀ i, τ (m i) = τ i)
    (hnest : ∀ a b, τ a = τ b → a < b → b < m a → a < m b ∧ m b < m a) :
    ∀ a b, a < b → b < m a → a < m b ∧ m b < m a := by
  intro a b hab hbm
  by_cases hl : τ a = τ b
  · exact hnest a b hl hab hbm
  have h1 : m b ≠ a := fun h => hl (by rw [← h, hpres])
  have h2 : m b ≠ m a := fun h => hl (by rw [← hpres a, ← h, hpres])
  rcases lt_trichotomy (m b) a with hlt | heq | hgt
  · exact absurd (hτ (m b) a b (m a) hlt hab hbm (hpres b) (hpres a).symm)
      (fun h => hl ((hpres b).symm.trans h).symm)
  · exact absurd heq h1
  · rcases lt_trichotomy (m b) (m a) with hlt' | heq' | hgt'
    · exact ⟨hgt, hlt'⟩
    · exact absurd heq' h2
    · exact absurd (hτ a b (m a) (m b) hab hbm hgt' (hpres a).symm (hpres b).symm) hl

/-- A family of crossingless matchings, one on the feet of each track, presented as a single
label-preserving fixed-point-free involution that is crossingless within each track. -/
structure TrackwiseMatching (τ : Fin k → T) where
  /-- The partner of a foot. -/
  toFun : Fin k → Fin k
  invol : ∀ i, toFun (toFun i) = i
  ne : ∀ i, toFun i ≠ i
  pres : ∀ i, τ (toFun i) = τ i
  nest : ∀ a b, τ a = τ b → a < b → b < toFun a → a < toFun b ∧ toFun b < toFun a

/-- **Track-respecting matchings can be chosen track by track** (paper lines 4062-4067,
4115-4116): when track labels do not interleave, the crossingless matchings pairing feet in the
same track are exactly the families of crossingless matchings of the separate tracks. -/
def trackwiseEquiv {τ : Fin k → T} (hτ : NonInterleaving τ) :
    {m : Matching k // ∀ i, τ (m i) = τ i} ≃ TrackwiseMatching τ where
  toFun m :=
    { toFun := m.1
      invol := m.1.invol'
      ne := m.1.ne'
      pres := m.2
      nest := fun a b _ hab hbm => m.1.nest' a b hab hbm }
  invFun t :=
    ⟨{ toFun := t.toFun
       invol' := t.invol
       ne' := t.ne
       nest' := nest_of_trackwise hτ t.toFun t.pres t.nest }, t.pres⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace Spine

variable {E : Type*} (S : Spine E)

/-- The track of a foot on the edge `e`: its sequences of oriented edges in both directions
(paper lines 4024-4026). -/
def track (e : E) (i : Fin (S.k e)) : Bool → ℕ → E × Bool :=
  fun s n => (S.step^[n] ⟨(e, s), i⟩).1

/-- A word respects tracks exactly when each of its matchings preserves the track labels. -/
theorem respects_iff_track (b : S.Bars) :
    S.Respects b ↔ ∀ e, ∀ m ∈ b e, ∀ i, S.track e (m i) = S.track e i := by
  constructor
  · intro h e m hm i
    funext s n
    exact (h e m hm s i n).symm
  · intro h e m hm s i n
    exact (congrFun (congrFun (h e m hm i) s) n).symm

end Spine

end ExoticS4.PlanarHom
