import ExoticS4.Paper.PlanarHom.Tracks

/-!
# Tracks cross an edge in the same order on both levels (paper X, lines 4062-4067)

The paper asserts: "Tracks common to the two levels appear in opposite orders on the two parts of
the bent boundary ... Thus two track labels never interleave around the boundary".  The reason,
not spelled out there, is that the order in which two disjoint normal arcs with different edge
sequences cross an edge is determined by the sequences: follow the two strands until they part.
This file proves that statement from two local planarity properties of the strand intervals in a
vertex disk, and deduces that track labels never interleave
(`Spine.Planar.nonInterleaving_track`), so that `trackwiseEquiv` applies at every edge.

## The planarity data

`Spine.Planar S` records, for each port foot, its level (which of the two multicurves it belongs
to) and its position across the edge, and assumes:

* `parallel`: for two strand intervals of one level running from a port `P` to the same port
  `Q`, whether the order across `P` agrees with the order across `Q` does not depend on the
  level (disjoint parallel arcs in a disk: it depends only on the transverse orientations);
* `diverge`: for two strand intervals of one level running from a port `P` to different ports
  `Q ≠ R`, their order across `P` does not depend on the level (disjoint arcs in a disk: it is
  the cyclic order of `P`, `Q`, `R`);
* the bent-boundary convention of lines 4035-4037: the feet of the first level come first, in
  order across the edge, followed by those of the second level in reverse order.

These hold for two multicurves in normal form with respect to a ribbon spine; they are the only
planarity input.
-/

namespace ExoticS4.PlanarHom

namespace Spine

variable {E : Type*} (S : Spine E)

/-- Planarity data for the strand intervals of a spine carrying two multicurves. -/
structure Planar where
  /-- The level (multicurve) of a foot: `false` for the first, `true` for the second. -/
  level : S.PFoot → Bool
  /-- The position of a foot across its edge. -/
  pos : S.PFoot → ℕ
  /-- The number of feet of the first level on an edge. -/
  split : E → ℕ
  level_side : ∀ e s i, level ⟨(e, !s), i⟩ = level ⟨(e, s), i⟩
  pos_side : ∀ e s i, pos ⟨(e, !s), i⟩ = pos ⟨(e, s), i⟩
  level_ι : ∀ x, level (S.ι x) = level x
  /-- Parallel strand intervals: order preservation from `P` to `Q` is independent of level. -/
  parallel : ∀ x y x' y' : S.PFoot, x.1 = y.1 → x'.1 = x.1 → y'.1 = x.1 →
    level x = level y → level x' = level y' → (S.ι x).1 = (S.ι y).1 →
    (S.ι x').1 = (S.ι x).1 → (S.ι y').1 = (S.ι x).1 →
    ((pos x < pos y ↔ pos (S.ι x) < pos (S.ι y)) ↔
      (pos x' < pos y' ↔ pos (S.ι x') < pos (S.ι y')))
  /-- Diverging strand intervals: their order across `P` is independent of level. -/
  diverge : ∀ x y x' y' : S.PFoot, x.1 = y.1 → x'.1 = x.1 → y'.1 = x.1 →
    level x = level y → level x' = level y' → (S.ι x).1 ≠ (S.ι y).1 →
    (S.ι x').1 = (S.ι x).1 → (S.ι y').1 = (S.ι y).1 →
    (pos x < pos y ↔ pos x' < pos y')
  /-- The first level occupies the first part of the bent boundary. -/
  level_iff : ∀ e s (i : Fin (S.k e)), level ⟨(e, s), i⟩ = false ↔ i.val < split e
  /-- On the first level the bent order is the order across the edge. -/
  pos_first : ∀ e s (i j : Fin (S.k e)), level ⟨(e, s), i⟩ = false →
    level ⟨(e, s), j⟩ = false → (pos ⟨(e, s), i⟩ < pos ⟨(e, s), j⟩ ↔ i < j)
  /-- On the second level the bent order is the reverse of the order across the edge. -/
  pos_second : ∀ e s (i j : Fin (S.k e)), level ⟨(e, s), i⟩ = true →
    level ⟨(e, s), j⟩ = true → (pos ⟨(e, s), i⟩ < pos ⟨(e, s), j⟩ ↔ j < i)

variable {S}

theorem step_fst_eq_iff (a b : S.PFoot) :
    (S.step a).1 = (S.step b).1 ↔ (S.ι a).1 = (S.ι b).1 := by
  simp only [step, Prod.ext_iff]
  rw [Bool.not_inj_iff]

namespace Planar

variable (D : S.Planar)

theorem level_step (x : S.PFoot) : D.level (S.step x) = D.level x :=
  (D.level_side (S.ι x).1.1 (S.ι x).1.2 (S.ι x).2).trans (D.level_ι x)

theorem pos_step (x : S.PFoot) : D.pos (S.step x) = D.pos (S.ι x) :=
  D.pos_side (S.ι x).1.1 (S.ι x).1.2 (S.ι x).2

/-- **Two strands with different edge sequences cross a port in an order determined by the
sequences.**  If `x, y` are feet of one level at a port, `x', y'` are feet of one level at the
same port, `x'` follows the same edges as `x` and `y'` the same edges as `y`, and `x`, `y` part
after `n` steps, then `x` precedes `y` exactly when `x'` precedes `y'`. -/
theorem same_order (n : ℕ) : ∀ x y x' y' : S.PFoot, x.1 = y.1 → x'.1 = x.1 → y'.1 = x.1 →
    D.level x = D.level y → D.level x' = D.level y' →
    (∀ j, (S.step^[j] x').1 = (S.step^[j] x).1) → (∀ j, (S.step^[j] y').1 = (S.step^[j] y).1) →
    (S.step^[n] x).1 ≠ (S.step^[n] y).1 → (D.pos x < D.pos y ↔ D.pos x' < D.pos y') := by
  induction n with
  | zero =>
    intro x y x' y' hxy _ _ _ _ _ _ hne
    exact absurd hxy hne
  | succ n ih =>
    intro x y x' y' hxy hx' hy' hl hl' hsx hsy hne
    have hιx : (S.ι x').1 = (S.ι x).1 := (step_fst_eq_iff _ _).1 (hsx 1)
    have hιy : (S.ι y').1 = (S.ι y).1 := (step_fst_eq_iff _ _).1 (hsy 1)
    by_cases hQ : (S.ι x).1 = (S.ι y).1
    · have key := ih (S.step x) (S.step y) (S.step x') (S.step y')
        ((step_fst_eq_iff _ _).2 hQ) ((step_fst_eq_iff _ _).2 hιx)
        ((step_fst_eq_iff _ _).2 (hιy.trans hQ.symm))
        (by rw [D.level_step, D.level_step, hl]) (by rw [D.level_step, D.level_step, hl'])
        (fun j => by
          rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]; exact hsx (j + 1))
        (fun j => by
          rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]; exact hsy (j + 1))
        (by rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]; exact hne)
      rw [D.pos_step, D.pos_step, D.pos_step, D.pos_step] at key
      have par := D.parallel x y x' y' hxy hx' hy' hl hl' hQ hιx (hιy.trans hQ.symm)
      tauto
    · exact D.diverge x y x' y' hxy hx' hy' hl hl' hQ hιx hιy

/-- The order across an edge of two feet in different tracks depends only on their tracks: it is
the same for any two pairs of feet of one level each. -/
theorem order_of_track (e : E) (u v u' v' : Fin (S.k e))
    (hl : D.level ⟨(e, false), u⟩ = D.level ⟨(e, false), v⟩)
    (hl' : D.level ⟨(e, false), u'⟩ = D.level ⟨(e, false), v'⟩)
    (hu : S.track e u' = S.track e u) (hv : S.track e v' = S.track e v)
    (hne : S.track e u ≠ S.track e v) :
    D.pos ⟨(e, false), u⟩ < D.pos ⟨(e, false), v⟩ ↔
      D.pos ⟨(e, false), u'⟩ < D.pos ⟨(e, false), v'⟩ := by
  obtain ⟨s, n, hsn⟩ : ∃ s n, S.track e u s n ≠ S.track e v s n := by
    by_contra hcon
    push Not at hcon
    exact hne (funext fun s => funext fun n => hcon s n)
  have hside : ∀ i : Fin (S.k e), D.pos ⟨(e, s), i⟩ = D.pos ⟨(e, false), i⟩ ∧
      D.level ⟨(e, s), i⟩ = D.level ⟨(e, false), i⟩ := by
    intro i
    cases s
    · exact ⟨rfl, rfl⟩
    · exact ⟨D.pos_side e false i, D.level_side e false i⟩
  have key := D.same_order n ⟨(e, s), u⟩ ⟨(e, s), v⟩ ⟨(e, s), u'⟩ ⟨(e, s), v'⟩ rfl rfl rfl
    (by rw [(hside u).2, (hside v).2, hl]) (by rw [(hside u').2, (hside v').2, hl'])
    (fun j => congrFun (congrFun hu s) j) (fun j => congrFun (congrFun hv s) j) hsn
  rw [(hside u).1, (hside v).1, (hside u').1, (hside v').1] at key
  exact key

include D in
/-- **Two track labels never interleave around the bent boundary** (paper X, line 4066). -/
theorem nonInterleaving_track (e : E) : NonInterleaving (S.track e) := by
  intro a b c d hab hbc hcd hac hbd
  by_contra hne
  have hlev := fun i : Fin (S.k e) => D.level_iff e false i
  have hfalse : ∀ {i j : Fin (S.k e)}, i < j → D.level ⟨(e, false), j⟩ = false →
      D.level ⟨(e, false), i⟩ = false := fun {i j} hij hj =>
    (hlev i).2 (lt_trans hij ((hlev j).1 hj))
  have htrue : ∀ {i j : Fin (S.k e)}, i < j → D.level ⟨(e, false), i⟩ = true →
      D.level ⟨(e, false), j⟩ = true := fun {i j} hij hi => by
    by_contra hj
    rw [Bool.not_eq_true] at hj
    rw [hfalse hij hj] at hi
    exact Bool.false_ne_true hi
  cases hc : D.level ⟨(e, false), c⟩ with
  | false =>
    have hb := hfalse hbc hc
    have ha := hfalse hab hb
    have key := D.order_of_track e a b c b (ha.trans hb.symm) (hc.trans hb.symm) hac.symm rfl hne
    rw [D.pos_first e false a b ha hb, D.pos_first e false c b hc hb] at key
    exact absurd (key.1 hab) (not_lt.2 hbc.le)
  | true =>
    have hd := htrue hcd hc
    cases hb : D.level ⟨(e, false), b⟩ with
    | true =>
      have key := D.order_of_track e b c d c (hb.trans hc.symm) (hd.trans hc.symm) hbd.symm rfl
        (fun h => hne (hac.trans h.symm))
      rw [D.pos_second e false b c hb hc, D.pos_second e false d c hd hc] at key
      exact absurd (key.2 hcd) (not_lt.2 hbc.le)
    | false =>
      have ha := hfalse hab hb
      have key := D.order_of_track e a b c d (ha.trans hb.symm) (hc.trans hd.symm) hac.symm
        hbd.symm hne
      rw [D.pos_first e false a b ha hb, D.pos_second e false c d hc hd] at key
      exact absurd (key.1 hab) (not_lt.2 hcd.le)

/-- At every edge, the track-respecting crossingless matchings are the families of crossingless
matchings of the separate tracks (paper X, lines 4062-4067 and 4115-4116). -/
def trackwiseEquiv (e : E) :
    {m : Matching (S.k e) // ∀ i, S.track e (m i) = S.track e i} ≃
      TrackwiseMatching (S.track e) :=
  PlanarHom.trackwiseEquiv (D.nonInterleaving_track e)

end Planar

end Spine

end ExoticS4.PlanarHom
