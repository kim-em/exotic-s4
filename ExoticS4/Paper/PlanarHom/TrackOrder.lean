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

* `parallel`: for two distinct strand intervals of one level running from a port `P` to the same
  port `Q`, whether the order across `P` agrees with the order across `Q` is the same for any two
  such distinct pairs, independent of the level (disjoint parallel arcs in a disk either all
  preserve or all reverse `pos`, depending only on the boundary orientations of `P` and `Q`;
  distinctness on both pairs prevents substituting a repeated foot `x' = y' = x`, which would
  collapse the right-hand side to `False ↔ False` and falsely force order preservation);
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
  /-- Parallel strand intervals: for distinct pairs `x ≠ y` and `x' ≠ y'`, whether order across `P`
  agrees with order across `Q` is independent of the pair and level. -/
  parallel : ∀ x y x' y' : S.PFoot, x ≠ y → x' ≠ y' →
    x.1 = y.1 → x'.1 = x.1 → y'.1 = x.1 →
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
      have hxne : x ≠ y := fun h ↦ hne (h ▸ rfl)
      have hx'ne : x' ≠ y' := fun h ↦ hne ((hsx (n + 1)).symm.trans (h ▸ hsy (n + 1)))
      have par := D.parallel x y x' y' hxne hx'ne hxy hx' hy' hl hl' hQ hιx (hιy.trans hQ.symm)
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

/-- Distinct feet of the same level at the same port have distinct positions across the edge. -/
theorem pos_ne_of_ne {x y : S.PFoot} (hne : x ≠ y) (hp : x.1 = y.1)
    (hl : D.level x = D.level y) : D.pos x ≠ D.pos y := by
  rcases x with ⟨⟨e, s⟩, i⟩
  rcases y with ⟨⟨e', s'⟩, j⟩
  cases hp
  have hij : i ≠ j := fun h ↦ hne (congrArg _ h)
  cases hli : D.level ⟨(e, s), i⟩
  · have hlj : D.level ⟨(e, s), j⟩ = false := hl.symm.trans hli
    rcases lt_or_gt_of_ne hij with h | h
    · exact ne_of_lt ((D.pos_first e s i j hli hlj).2 h)
    · exact ne_of_gt ((D.pos_first e s j i hlj hli).2 h)
  · have hlj : D.level ⟨(e, s), j⟩ = true := hl.symm.trans hli
    rcases lt_or_gt_of_ne hij with h | h
    · exact ne_of_gt ((D.pos_second e s j i hlj hli).2 h)
    · exact ne_of_lt ((D.pos_second e s i j hli hlj).2 h)

/-- Every `Planar` structure induces a port-pair transport sign `rev P Q` recording whether
parallel strand intervals from `P` to `Q` reverse (`true`) or preserve (`false`) `pos`. -/
theorem exists_transportSign : ∃ rev : E × Bool → E × Bool → Bool,
    ∀ x y : S.PFoot, x.1 = y.1 → D.level x = D.level y → (S.ι x).1 = (S.ι y).1 →
      (D.pos x < D.pos y ↔
        if rev x.1 (S.ι x).1 then D.pos (S.ι y) < D.pos (S.ι x)
        else D.pos (S.ι x) < D.pos (S.ι y)) := by
  classical
  refine ⟨fun P Q ↦ decide (∃ x₀ y₀ : S.PFoot, x₀ ≠ y₀ ∧ x₀.1 = P ∧ y₀.1 = P ∧
    D.level x₀ = D.level y₀ ∧ (S.ι x₀).1 = Q ∧ (S.ι y₀).1 = Q ∧
    ¬ (D.pos x₀ < D.pos y₀ ↔ D.pos (S.ι x₀) < D.pos (S.ι y₀))), ?_⟩
  intro x y hp hl hQ
  by_cases hxy : x = y
  · subst hxy
    split_ifs <;> simp
  · have hιxy : S.ι x ≠ S.ι y := fun h ↦ hxy (by rw [← S.ι_ι x, h, S.ι_ι])
    have hposι : D.pos (S.ι x) ≠ D.pos (S.ι y) :=
      D.pos_ne_of_ne hιxy hQ ((D.level_ι x).trans (hl.trans (D.level_ι y).symm))
    split_ifs with hrev
    · obtain ⟨x₀, y₀, hx₀y₀, hx₀P, hy₀P, hl₀, hιx₀Q, hιy₀Q, hnot⟩ := of_decide_eq_true hrev
      have par := D.parallel x y x₀ y₀ hxy hx₀y₀ hp (hx₀P.trans rfl) (hy₀P.trans rfl)
        hl hl₀ hQ hιx₀Q hιy₀Q
      have hnot' : ¬ (D.pos x < D.pos y ↔ D.pos (S.ι x) < D.pos (S.ι y)) :=
        fun h ↦ hnot (par.1 h)
      have hlt_iff : D.pos (S.ι y) < D.pos (S.ι x) ↔ ¬ D.pos (S.ι x) < D.pos (S.ι y) := by omega
      tauto
    · simp only [decide_eq_true_eq, not_exists, not_and, Classical.not_not] at hrev
      exact hrev x y hxy rfl hp.symm hl rfl hQ.symm

include D in
/-- Within a single level on an edge, every track occupies a contiguous interval of feet
(paper X, line 4064). -/
theorem contiguous_track (e : E) {a b c : Fin (S.k e)} (hab : a < b) (hbc : b < c)
    (hl : D.level ⟨(e, false), a⟩ = D.level ⟨(e, false), c⟩)
    (hac : S.track e a = S.track e c) : S.track e a = S.track e b := by
  by_contra hne
  have hlev := fun i : Fin (S.k e) ↦ D.level_iff e false i
  cases hla : D.level ⟨(e, false), a⟩
  · have hlc : D.level ⟨(e, false), c⟩ = false := hl.symm.trans hla
    have hlb : D.level ⟨(e, false), b⟩ = false := (hlev b).2 (lt_trans hbc ((hlev c).1 hlc))
    have key := D.order_of_track e a b c b (hla.trans hlb.symm) (hlc.trans hlb.symm)
      hac.symm rfl hne
    rw [D.pos_first e false a b hla hlb, D.pos_first e false c b hlc hlb] at key
    exact absurd (key.1 hab) (not_lt.2 hbc.le)
  · have hlc : D.level ⟨(e, false), c⟩ = true := hl.symm.trans hla
    have hlb : D.level ⟨(e, false), b⟩ = true := by
      by_contra hb
      rw [Bool.not_eq_true] at hb
      exact Bool.false_ne_true (((hlev a).2 (lt_trans hab ((hlev b).1 hb))).symm.trans hla)
    have key := D.order_of_track e a b c b (hla.trans hlb.symm) (hlc.trans hlb.symm)
      hac.symm rfl hne
    rw [D.pos_second e false a b hla hlb, D.pos_second e false c b hlc hlb] at key
    exact absurd (key.2 hbc) (not_lt.2 hab.le)

end Planar

/-- Normal-form planarity data on vertex disks: at each vertex disk (cut at a basepoint between
ports), `diskPos` records the boundary coordinate of each foot, ports occupy disjoint contiguous
intervals, `orient` relates `pos` to `diskPos`, and same-level strand intervals do not cross. -/
structure DiskPlanar (S : Spine E) (V : Type*) where
  /-- The level (multicurve) of a foot: `false` for the first, `true` for the second. -/
  level : S.PFoot → Bool
  /-- The position of a foot across its edge. -/
  pos : S.PFoot → ℕ
  /-- The number of feet of the first level on an edge. -/
  split : E → ℕ
  /-- The vertex to which a port is incident. -/
  vertex : E × Bool → V
  /-- Unrolled boundary position of a foot around its vertex disk. -/
  diskPos : S.PFoot → ℕ
  /-- Boundary orientation of a port: `false` if `pos` increases with `diskPos`, `true` if
  opposite. -/
  orient : E × Bool → Bool
  level_side : ∀ e s i, level ⟨(e, !s), i⟩ = level ⟨(e, s), i⟩
  pos_side : ∀ e s i, pos ⟨(e, !s), i⟩ = pos ⟨(e, s), i⟩
  level_ι : ∀ x, level (S.ι x) = level x
  vertex_ι : ∀ x, vertex (S.ι x).1 = vertex x.1
  port_orient : ∀ x y : S.PFoot, x ≠ y → x.1 = y.1 → level x = level y →
    (pos x < pos y ↔
      if orient x.1 then diskPos y < diskPos x else diskPos x < diskPos y)
  port_disjoint : ∀ a b : S.PFoot, vertex a.1 = vertex b.1 → a.1 ≠ b.1 →
    diskPos a ≠ diskPos b
  port_contiguous : ∀ a b c : S.PFoot, vertex a.1 = vertex b.1 → a.1 = c.1 →
    diskPos a < diskPos b → diskPos b < diskPos c → b.1 = a.1
  noncrossing : ∀ x y : S.PFoot, vertex x.1 = vertex y.1 → level x = level y →
    diskPos x < diskPos y → diskPos y < diskPos (S.ι x) →
    diskPos x < diskPos (S.ι y) ∧ diskPos (S.ι y) < diskPos (S.ι x)
  level_iff : ∀ e s (i : Fin (S.k e)), level ⟨(e, s), i⟩ = false ↔ i.val < split e
  pos_first : ∀ e s (i j : Fin (S.k e)), level ⟨(e, s), i⟩ = false →
    level ⟨(e, s), j⟩ = false → (pos ⟨(e, s), i⟩ < pos ⟨(e, s), j⟩ ↔ i < j)
  pos_second : ∀ e s (i j : Fin (S.k e)), level ⟨(e, s), i⟩ = true →
    level ⟨(e, s), j⟩ = true → (pos ⟨(e, s), i⟩ < pos ⟨(e, s), j⟩ ↔ j < i)

namespace DiskPlanar

variable {V : Type*} (D : S.DiskPlanar V)

theorem diskPos_ne_of_ne {x y : S.PFoot} (hne : x ≠ y) (hp : x.1 = y.1)
    (hl : D.level x = D.level y) : D.diskPos x ≠ D.diskPos y := by
  have hpos : D.pos x < D.pos y ∨ D.pos y < D.pos x := by
    rcases x with ⟨⟨e, s⟩, i⟩
    rcases y with ⟨⟨e', s'⟩, j⟩
    cases hp
    have hij : i ≠ j := fun h ↦ hne (congrArg _ h)
    cases hli : D.level ⟨(e, s), i⟩
    · have hlj : D.level ⟨(e, s), j⟩ = false := hl.symm.trans hli
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl ((D.pos_first e s i j hli hlj).2 h)
      · exact Or.inr ((D.pos_first e s j i hlj hli).2 h)
    · have hlj : D.level ⟨(e, s), j⟩ = true := hl.symm.trans hli
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inr ((D.pos_second e s j i hlj hli).2 h)
      · exact Or.inl ((D.pos_second e s i j hli hlj).2 h)
  intro heq
  rcases hpos with h | h
  · rw [D.port_orient x y hne hp hl, heq] at h
    split_ifs at h <;> exact lt_irrefl _ h
  · rw [D.port_orient y x hne.symm hp.symm hl.symm, heq] at h
    split_ifs at h <;> exact lt_irrefl _ h

theorem port_lt_imp {a b a' b' : S.PFoot} (hv : D.vertex a.1 = D.vertex b.1) (hne : a.1 ≠ b.1)
    (ha' : a'.1 = a.1) (hb' : b'.1 = b.1) (hab : D.diskPos a < D.diskPos b) :
    D.diskPos a' < D.diskPos b' := by
  have ha'b : D.diskPos a' < D.diskPos b := by
    rcases lt_trichotomy (D.diskPos a') (D.diskPos b) with h | h | h
    · exact h
    · exact absurd h (D.port_disjoint a' b (ha' ▸ hv) (ha' ▸ hne))
    · exact absurd (D.port_contiguous a b a' hv ha'.symm hab h) hne.symm
  rcases lt_trichotomy (D.diskPos a') (D.diskPos b') with h | h | h
  · exact h
  · exact absurd h (D.port_disjoint a' b' (by rw [ha', hb', hv]) (by rw [ha', hb']; exact hne))
  · have hvb : D.vertex b'.1 = D.vertex a'.1 := by rw [hb', ha', hv]
    exact absurd (D.port_contiguous b' a' b hvb hb' h ha'b) (by rw [ha', hb']; exact hne)

theorem port_lt_iff {a b a' b' : S.PFoot} (hv : D.vertex a.1 = D.vertex b.1) (hne : a.1 ≠ b.1)
    (ha' : a'.1 = a.1) (hb' : b'.1 = b.1) :
    D.diskPos a < D.diskPos b ↔ D.diskPos a' < D.diskPos b' :=
  ⟨D.port_lt_imp hv hne ha' hb',
    D.port_lt_imp (by rw [ha', hb', hv]) (by rw [ha', hb']; exact hne) ha'.symm hb'.symm⟩

theorem diskPos_parallel_imp {x y : S.PFoot} (hp : x.1 = y.1) (hl : D.level x = D.level y)
    (hQ : (S.ι x).1 = (S.ι y).1) (hxy : D.diskPos x < D.diskPos y) :
    D.diskPos (S.ι y) < D.diskPos (S.ι x) := by
  have hxne : x ≠ y := fun h ↦ lt_irrefl _ (h ▸ hxy)
  have hιne : S.ι x ≠ S.ι y := fun h ↦ hxne (by rw [← S.ι_ι x, h, S.ι_ι])
  have hPQ : x.1 ≠ (S.ι x).1 := fun h ↦ S.ι_edge x (congrArg Prod.fst h).symm
  have hv : D.vertex x.1 = D.vertex (S.ι x).1 := (D.vertex_ι x).symm
  rcases lt_trichotomy (D.diskPos y) (D.diskPos (S.ι x)) with hyι | hyι | hιy
  · exact (D.noncrossing x y (hp ▸ rfl) hl hxy hyι).2
  · exact absurd hyι (D.port_disjoint y (S.ι x) (hp ▸ hv) (hp ▸ hPQ))
  · have hιyx : D.diskPos (S.ι y) < D.diskPos x :=
      D.port_lt_imp (a := S.ι x) (b := y) (hp ▸ hv).symm (hp ▸ hPQ).symm hQ.symm hp hιy
    have hposι : D.diskPos (S.ι x) ≠ D.diskPos (S.ι y) :=
      D.diskPos_ne_of_ne hιne hQ ((D.level_ι x).trans (hl.trans (D.level_ι y).symm))
    rcases lt_or_gt_of_ne hposι with hlt | hgt
    · have key := D.noncrossing (S.ι x) (S.ι y) (hQ ▸ rfl)
        ((D.level_ι x).trans (hl.trans (D.level_ι y).symm)) hlt (by simpa using hιyx)
      simp only [S.ι_ι] at key
      exact absurd hxy (not_lt.2 key.2.le)
    · exact hgt

theorem diskPos_parallel_rev {x y : S.PFoot} (hp : x.1 = y.1) (hl : D.level x = D.level y)
    (hQ : (S.ι x).1 = (S.ι y).1) :
    D.diskPos x < D.diskPos y ↔ D.diskPos (S.ι y) < D.diskPos (S.ι x) :=
  ⟨D.diskPos_parallel_imp hp hl hQ, fun h ↦ by
    have key := D.diskPos_parallel_imp hQ.symm
      ((D.level_ι y).trans (hl.symm.trans (D.level_ι x).symm)) (by simp [hp]) h
    simpa using key⟩

/-- Cyclic order of three distinct boundary positions along a cut vertex disk. -/
def CyclicOrder (p q r : ℕ) : Prop :=
  (p < q ∧ q < r) ∨ (q < r ∧ r < p) ∨ (r < p ∧ p < q)

theorem diskPos_diverge_not_lt {x y : S.PFoot} (hp : x.1 = y.1) (hl : D.level x = D.level y)
    (hcyc : CyclicOrder (D.diskPos x) (D.diskPos (S.ι x)) (D.diskPos (S.ι y))) :
    ¬ D.diskPos x < D.diskPos y := by
  intro hxy
  have hPQ : x.1 ≠ (S.ι x).1 := fun h ↦ S.ι_edge x (congrArg Prod.fst h).symm
  have hvQ : D.vertex x.1 = D.vertex (S.ι x).1 := (D.vertex_ι x).symm
  have hvR : D.vertex x.1 = D.vertex (S.ι y).1 := hp.symm ▸ (D.vertex_ι y).symm
  rcases hcyc with ⟨hpq, hqr⟩ | ⟨hqr, hrp⟩ | ⟨hrp, hpq⟩
  · have hyq : D.diskPos y < D.diskPos (S.ι x) := D.port_lt_imp hvQ hPQ hp.symm rfl hpq
    exact absurd (D.noncrossing x y (hp ▸ rfl) hl hxy hyq).2 (not_lt.2 hqr.le)
  · have key := D.noncrossing (S.ι x) (S.ι y) (hvQ.symm.trans hvR)
      ((D.level_ι x).trans (hl.trans (D.level_ι y).symm)) hqr (by simpa using hrp)
    simp only [S.ι_ι] at key
    exact absurd hxy (not_lt.2 key.2.le)
  · have hyq : D.diskPos y < D.diskPos (S.ι x) := D.port_lt_imp hvQ hPQ hp.symm rfl hpq
    have key := D.noncrossing (S.ι y) x hvR.symm ((D.level_ι y).trans hl.symm) hrp
      (by simpa using hxy)
    simp only [S.ι_ι] at key
    exact absurd hyq (not_lt.2 key.2.le)

/-- Normal-form non-crossing chord data on the vertex disks satisfy `Spine.Planar`. -/
def toPlanar : S.Planar where
  level := D.level
  pos := D.pos
  split := D.split
  level_side := D.level_side
  pos_side := D.pos_side
  level_ι := D.level_ι
  level_iff := D.level_iff
  pos_first := D.pos_first
  pos_second := D.pos_second
  parallel := by
    intro x y x' y' hxne hx'ne hp hx' hy' hl hl' hQ hιx hιy
    have hιne : S.ι x ≠ S.ι y := fun h ↦ hxne (by rw [← S.ι_ι x, h, S.ι_ι])
    have hι'ne : S.ι x' ≠ S.ι y' := fun h ↦ hx'ne (by rw [← S.ι_ι x', h, S.ι_ι])
    have hdne : D.diskPos x ≠ D.diskPos y := D.diskPos_ne_of_ne hxne hp hl
    have hd'ne : D.diskPos x' ≠ D.diskPos y' :=
      D.diskPos_ne_of_ne hx'ne (hx'.trans hy'.symm) hl'
    have hιdne : D.diskPos (S.ι x) ≠ D.diskPos (S.ι y) :=
      D.diskPos_ne_of_ne hιne hQ ((D.level_ι x).trans (hl.trans (D.level_ι y).symm))
    have hι'dne : D.diskPos (S.ι x') ≠ D.diskPos (S.ι y') :=
      D.diskPos_ne_of_ne hι'ne (hιx.trans hιy.symm)
        ((D.level_ι x').trans (hl'.trans (D.level_ι y').symm))
    rw [D.port_orient x y hxne hp hl,
      D.port_orient (S.ι x) (S.ι y) hιne hQ ((D.level_ι x).trans (hl.trans (D.level_ι y).symm)),
      D.port_orient x' y' hx'ne (hx'.trans hy'.symm) hl',
      D.port_orient (S.ι x') (S.ι y') hι'ne (hιx.trans hιy.symm)
        ((D.level_ι x').trans (hl'.trans (D.level_ι y').symm)),
      hx', hιx]
    have hrev := D.diskPos_parallel_rev hp hl hQ
    have hrev' := D.diskPos_parallel_rev (hx'.trans hy'.symm) hl' (hιx.trans hιy.symm)
    cases D.orient x.1 <;> cases D.orient (S.ι x).1 <;> simp <;> omega
  diverge := by
    intro x y x' y' hp hx' hy' hl hl' hQR hιx hιy
    have hxne : x ≠ y := fun h ↦ hQR (by rw [h])
    have hx'ne : x' ≠ y' := fun h ↦ hQR (by rw [← hιx, ← hιy, h])
    have hPQ : x.1 ≠ (S.ι x).1 := fun h ↦ S.ι_edge x (congrArg Prod.fst h).symm
    have hPR : x.1 ≠ (S.ι y).1 := fun h ↦ S.ι_edge y (congrArg Prod.fst (hp.symm.trans h)).symm
    have hvQ : D.vertex x.1 = D.vertex (S.ι x).1 := (D.vertex_ι x).symm
    have hvR : D.vertex x.1 = D.vertex (S.ι y).1 := hp.symm ▸ (D.vertex_ι y).symm
    have hdne : D.diskPos x ≠ D.diskPos y := D.diskPos_ne_of_ne hxne hp hl
    have hd'ne : D.diskPos x' ≠ D.diskPos y' :=
      D.diskPos_ne_of_ne hx'ne (hx'.trans hy'.symm) hl'
    have hdisk_iff : ∀ {u v : S.PFoot}, u ≠ v → u.1 = x.1 → v.1 = x.1 →
        D.level u = D.level v → (S.ι u).1 = (S.ι x).1 → (S.ι v).1 = (S.ι y).1 →
        (D.diskPos u < D.diskPos v ↔
          CyclicOrder (D.diskPos x) (D.diskPos (S.ι y)) (D.diskPos (S.ι x))) := by
      intro u v huvne huP hvP hluv hιu hιv
      have hd_uv : D.diskPos u ≠ D.diskPos v :=
        D.diskPos_ne_of_ne huvne (huP.trans hvP.symm) hluv
      have hpq_ne : D.diskPos x ≠ D.diskPos (S.ι x) := D.port_disjoint x (S.ι x) hvQ hPQ
      have hpr_ne : D.diskPos x ≠ D.diskPos (S.ι y) := D.port_disjoint x (S.ι y) hvR hPR
      have hqr_ne : D.diskPos (S.ι x) ≠ D.diskPos (S.ι y) :=
        D.port_disjoint (S.ι x) (S.ι y) (hvQ.symm.trans hvR) hQR
      have e_pq := D.port_lt_iff hvQ hPQ huP hιu
      have e_qp := D.port_lt_iff hvQ.symm hPQ.symm hιu huP
      have e_pr := D.port_lt_iff hvR hPR huP hιv
      have e_rp := D.port_lt_iff hvR.symm hPR.symm hιv huP
      have e_qr := D.port_lt_iff (hvQ.symm.trans hvR) hQR hιu hιv
      have e_rq := D.port_lt_iff (hvR.symm.trans hvQ) hQR.symm hιv hιu
      have e_vq := D.port_lt_iff hvQ hPQ hvP hιu
      have e_qv := D.port_lt_iff hvQ.symm hPQ.symm hιu hvP
      have e_vr := D.port_lt_iff hvR hPR hvP hιv
      have e_rv := D.port_lt_iff hvR.symm hPR.symm hιv hvP
      constructor
      · intro huv
        by_contra hncyc
        have hcyc_uv : CyclicOrder (D.diskPos u) (D.diskPos (S.ι u)) (D.diskPos (S.ι v)) := by
          unfold CyclicOrder at hncyc ⊢; omega
        exact D.diskPos_diverge_not_lt (huP.trans hvP.symm) hluv hcyc_uv huv
      · intro hcyc
        by_contra hnuv
        have hvu : D.diskPos v < D.diskPos u := by omega
        have hcyc_vu : CyclicOrder (D.diskPos v) (D.diskPos (S.ι v)) (D.diskPos (S.ι u)) := by
          unfold CyclicOrder at hcyc ⊢; omega
        exact D.diskPos_diverge_not_lt (hvP.trans huP.symm) hluv.symm hcyc_vu hvu
    have hdisk : D.diskPos x < D.diskPos y ↔ D.diskPos x' < D.diskPos y' :=
      (hdisk_iff hxne rfl hp.symm hl rfl rfl).trans (hdisk_iff hx'ne hx' hy' hl' hιx hιy).symm
    rw [D.port_orient x y hxne hp hl, D.port_orient x' y' hx'ne (hx'.trans hy'.symm) hl', hx']
    cases D.orient x.1 <;> simp <;> omega

end DiskPlanar

end Spine

end ExoticS4.PlanarHom
