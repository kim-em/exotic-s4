import ExoticS4.Paper.PlanarHom.ListEnds
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Fin.Basic

/-!
# Degree-zero words of the cut complex (paper X, Proposition 7.2)

This file sets up the combinatorial objects behind the paragraphs "Degrees in the cut complex"
and "Propagation of the matching along a track" in the proof of Proposition 7.2 (Planar Hom
bounds) of "Exotic four-spheres detected by Khovanov homology" (text lines 4035-4114).

## The model

The paper chooses a ribbon spine for a planar surface `F`, subdivided to have no loop edge, puts
two multicurves in normal form on two levels of the spine, cuts transversely to the spine edges,
and bends the two lists of feet onto each cut disk (lines 4016-4037).  The cut complex `C` is
built from

* at each edge `e`, the normalized bar construction of the graded arc algebra on the `k e` feet
  of the bent disk, relative to its matching idempotents;
* at each vertex, the unlink formed by the strand intervals and the end matchings at the ports,
  in its dotted-circle basis.

Its basis words have `h = -r` and `δ = (N/2 - c) + 2d + ∑ (deg_q a_i - 1)` (lines 4041-4045).
The paper observes (lines 4055-4057) that a basis word of combined degree `δ = 0` has only
undotted two-interval circles (digons) and every bar letter is an undotted saddle of degree one
flipping two matching arcs.  Such a word is therefore determined by the sequence of matchings in
each bar.  This is what `Spine.Word` records.

We keep exactly the data used by the propagation argument:

* `Spine.k e` is the number of feet on the bent disk at the edge `e`;
* a *port* is a pair `(e, s)` of an edge and one of its two ends, and a *port foot* is a foot
  seen at a port;
* `Spine.ι` sends a port foot to the other end of its strand interval in the vertex disk.  The
  paper's conditions "each strand interval in a vertex disk runs between distinct ports" (line
  4022) and "the spine was subdivided to have no loop edge" (lines 4016-4017, 4091-4093) together
  give that the two ends of an interval lie on distinct *edges*; this is the only condition we
  impose (`Spine.ι_edge`).

The vertices of the spine, the planarity of the vertex unlinks, and the alternation of signs
around the bent boundary are *not* needed for the results proved here, so the model is more
general than the paper's geometric setting.  The results also do not use that matchings are
crossingless or that letters are surgeries, only that consecutive matchings in a bar are
distinct; we nevertheless keep the faithful definitions.
-/

namespace ExoticS4.PlanarHom

/-- A crossingless perfect matching of `k` feet, as a fixed-point-free involution of `Fin k`
without crossings: whenever `a < b < m a`, the partner of `b` also lies strictly between `a` and
`m a`.  These index the matching idempotents of the arc algebra. -/
@[ext]
structure Matching (k : ℕ) where
  /-- The partner of a foot. -/
  toFun : Fin k → Fin k
  invol' : ∀ i, toFun (toFun i) = i
  ne' : ∀ i, toFun i ≠ i
  nest' : ∀ a b, a < b → b < toFun a → a < toFun b ∧ toFun b < toFun a

namespace Matching

variable {k : ℕ}

instance : CoeFun (Matching k) fun _ => Fin k → Fin k := ⟨toFun⟩

@[simp] theorem invol (m : Matching k) (i : Fin k) : m (m i) = i := m.invol' i

theorem ne (m : Matching k) (i : Fin k) : m i ≠ i := m.ne' i

/-- `m'` is obtained from `m` by a *flip*: surgery on the two arcs `{a, m a}` and `{c, m c}`,
replacing them by `{a, c}` and `{m a, m c}`.  Since `a` may be replaced by `m a`, this covers both
reconnections; at most one of them is crossingless.  Between crossingless matchings these are
exactly the pairs for which the arc algebra has a (unique, undotted) basis element of quantum
degree one (paper lines 4056-4057). -/
def IsFlip (m m' : Matching k) : Prop :=
  ∃ a c, c ≠ a ∧ c ≠ m a ∧ m' a = c ∧ m' (m a) = m c ∧
    ∀ i, i ≠ a → i ≠ m a → i ≠ c → i ≠ m c → m' i = m i

theorem IsFlip.ne {m m' : Matching k} (h : m.IsFlip m') : m ≠ m' := by
  obtain ⟨a, c, -, hc, hac, -⟩ := h
  rintro rfl
  exact hc hac.symm

/-- Reversing a flip again gives a flip of the same two arcs (X l.4057–4058). -/
theorem IsFlip.symm {m m' : Matching k} (h : m.IsFlip m') : m'.IsFlip m := by
  obtain ⟨a, c, hca, hcma, hac, hmac, hrest⟩ := h
  refine ⟨a, m a, m.ne a, ?_, rfl, ?_, ?_⟩
  · rw [hac]
    exact hcma.symm
  · rw [hac, hmac]
  · simpa only [hac, hmac] using (fun i hi hia him hima => (hrest i hi him hia hima).symm)

end Matching

/-- The combinatorial data of a subdivided ribbon spine carrying two multicurves in normal form,
as used in the cut complex of Proposition 7.2: the number of feet on each edge, and the
strand intervals in the vertex disks. -/
structure Spine (E : Type*) where
  /-- The number of feet on the bent disk at an edge, counting the passages of both levels. -/
  k : E → ℕ
  /-- The other end of the strand interval starting at a port foot. -/
  ι : (Σ p : E × Bool, Fin (k p.1)) → (Σ p : E × Bool, Fin (k p.1))
  ι_ι : ∀ x, ι (ι x) = x
  /-- The two ends of a strand interval lie on distinct edges (intervals join distinct ports of
  a vertex, and there are no loop edges). -/
  ι_edge : ∀ x, (ι x).1.1 ≠ x.1.1

namespace Spine

variable {E : Type*} (S : Spine E)

/-- A port foot: a foot on the edge `p.1`, seen at the end `p.2` of that edge. -/
abbrev PFoot : Type _ := Σ p : E × Bool, Fin (S.k p.1)

/-- An assignment of a list of matchings to every edge.  Degree-zero basis words, and the basis
words appearing in their end faces, are both of this form (all circles undotted). -/
abbrev Bars : Type _ := ∀ e, List (Matching (S.k e))

attribute [simp] ι_ι

/-- Follow a strand one step: a foot about to leave its edge through the port `x.1` crosses the
vertex disk along its strand interval, enters the next edge, and heads for the far end of it. -/
def step (x : S.PFoot) : S.PFoot := ⟨((S.ι x).1.1, !(S.ι x).1.2), (S.ι x).2⟩

/-- Two feet follow the same next `j` oriented edges (paper line 4103). -/
def AgreeUpTo (j : ℕ) (x y : S.PFoot) : Prop := ∀ n ≤ j, (S.step^[n] x).1 = (S.step^[n] y).1

/-- The action of the matching at the chosen end of a bar on the feet (identity if the bar is
empty, which does not happen for words). -/
def endFun {k : ℕ} (l : List (Matching k)) (s : Bool) : Fin k → Fin k :=
  match endAt? s l with
  | some m => m
  | none => id

/-- The end matchings of the bars, acting on port feet: `endMap b x` is the other foot of the
corner through `x` in the closure strip at the port of `x`. -/
def endMap (b : S.Bars) (x : S.PFoot) : S.PFoot := ⟨x.1, endFun (b x.1.1) x.1.2 x.2⟩

/-- All matchings of the word, at an end or inside a bar, pair feet in the same track, i.e. feet
whose bi-infinite sequences of oriented edges coincide (paper lines 4024-4026 and 4060-4061).
These words span the subcomplex `A` of the cut complex. -/
def Respects (b : S.Bars) : Prop :=
  ∀ e, ∀ m ∈ b e, ∀ (s : Bool) (i : Fin (S.k e)) (n : ℕ),
    (S.step^[n] ⟨(e, s), i⟩).1 = (S.step^[n] ⟨(e, s), m i⟩).1

/-- The end face at the port `P`: remove the matching at that end of the bar on the edge `P.1`.
For a degree-zero word this is the result of applying the outermost flip of the bar at the vertex
(paper lines 4075-4078), the merge of two undotted circles having coefficient `1 · 1 = 1`. -/
def endFace [DecidableEq E] (b : S.Bars) (P : E × Bool) : S.Bars :=
  Function.update b P.1 (dropEnd P.2 (b P.1))

/-- A basis word of combined degree zero in the cut complex (paper lines 4055-4057): a bar of
matchings on every edge, consecutive ones related by flips, such that every vertex circle is a
digon. -/
@[ext]
structure Word where
  /-- The matching indices of the bar on each edge; the letters are the unique undotted
  degree-one generators between consecutive entries. -/
  bar : S.Bars
  ne_nil : ∀ e, bar e ≠ []
  chain : ∀ e, (bar e).IsChain Matching.IsFlip
  /-- Every vertex circle is a digon: starting at a port foot and following a corner, an
  interval, a corner and an interval returns to the start. -/
  digon : ∀ x, S.ι (S.endMap bar (S.ι (S.endMap bar x))) = x

variable {S}

theorem endMap_congr {b b' : S.Bars} {x : S.PFoot} (h : b x.1.1 = b' x.1.1) :
    S.endMap b x = S.endMap b' x := by
  simp only [endMap, h]

theorem endMap_of_endAt? {b : S.Bars} {x : S.PFoot} {m : Matching (S.k x.1.1)}
    (h : endAt? x.1.2 (b x.1.1) = some m) : S.endMap b x = ⟨x.1, m x.2⟩ := by
  simp only [endMap, endFun, h]

theorem exists_endMap_eq {b : S.Bars} (hb : ∀ e, b e ≠ []) (x : S.PFoot) :
    ∃ m ∈ b x.1.1, endAt? x.1.2 (b x.1.1) = some m ∧ S.endMap b x = ⟨x.1, m x.2⟩ := by
  obtain ⟨m, hm, hmem⟩ := endAt?_isSome (s := x.1.2) (hb x.1.1)
  exact ⟨m, hmem, hm, endMap_of_endAt? hm⟩

theorem endMap_endMap {b : S.Bars} (hb : ∀ e, b e ≠ []) (x : S.PFoot) :
    S.endMap b (S.endMap b x) = x := by
  obtain ⟨m, -, hm, hx⟩ := exists_endMap_eq hb x
  rw [hx, endMap_of_endAt? (x := ⟨x.1, m x.2⟩) hm]
  simp

/-- If all bars are nonempty and all vertex circles are digons, the end matchings commute with
the strand intervals. -/
theorem endMap_ι_of_digon {b : S.Bars} (hb : ∀ e, b e ≠ [])
    (hd : ∀ x, S.ι (S.endMap b (S.ι (S.endMap b x))) = x) (x : S.PFoot) :
    S.endMap b (S.ι x) = S.ι (S.endMap b x) := by
  have h := congrArg (S.endMap b) (congrArg S.ι (hd x))
  rw [S.ι_ι, endMap_endMap hb] at h
  exact h.symm

namespace Word

/-- In a degree-zero word the end matchings commute with the strand intervals.  Consequently the
end matching at a port is determined by the end matchings at the other edges: this is the source
of every uniqueness statement in the propagation argument. -/
theorem endMap_ι (w : S.Word) (x : S.PFoot) :
    S.endMap w.bar (S.ι x) = S.ι (S.endMap w.bar x) :=
  endMap_ι_of_digon w.ne_nil w.digon x

/-- If two degree-zero words have the same bars away from the edge `e`, then they have the same
end matchings at both ends of `e`. -/
theorem endMap_eq_of_eq_off (w w' : S.Word) (e : E) (h : ∀ e', e' ≠ e → w.bar e' = w'.bar e')
    (x : S.PFoot) : S.endMap w.bar x = S.endMap w'.bar x := by
  by_cases hx : x.1.1 = e
  · have h1 := w.endMap_ι (S.ι x)
    have h2 := w'.endMap_ι (S.ι x)
    rw [S.ι_ι] at h1 h2
    rw [h1, h2, endMap_congr (h _ (hx ▸ S.ι_edge x))]
  · exact endMap_congr (h _ hx)

theorem endAt?_eq_of_eq_off (w w' : S.Word) (e : E) (h : ∀ e', e' ≠ e → w.bar e' = w'.bar e')
    (P : E × Bool) : endAt? P.2 (w.bar P.1) = endAt? P.2 (w'.bar P.1) := by
  obtain ⟨m, hm, -⟩ := endAt?_isSome (s := P.2) (w.ne_nil P.1)
  obtain ⟨m', hm', -⟩ := endAt?_isSome (s := P.2) (w'.ne_nil P.1)
  rw [hm, hm']
  congr 1
  apply Matching.ext
  funext i
  have := w.endMap_eq_of_eq_off w' e h ⟨P, i⟩
  rw [endMap_of_endAt? hm, endMap_of_endAt? hm'] at this
  simpa using this

end Word

end Spine

end ExoticS4.PlanarHom
