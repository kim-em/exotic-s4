module

public import ExoticS4.Lib.Gl2.BrundanStroppel.Diagrams

/-!
# Circle orientations in the all-cup corner

Both matchings interchange parity. Relative to parity, an orientation is constant on
each circle. At the leftmost vertex, its down symbol marks an anticlockwise circle and its
up symbol marks a clockwise circle. This gives the correspondence with subsets of dotted
circles in Brundan–Stroppel I, §2 and (6.7)–(6.8), used in X 3984–3996.
-/

public noncomputable section

namespace ExoticS4.Gl2.BrundanStroppel

open Equiv

variable {m : ℕ}

/-- The circles of a cup matching and reflected cap matching. -/
abbrev Circle (a b : Matching m) := PairOrbit a.σ b.σ

/-- The circle containing the given vertex of the middle weight. -/
def circle (a b : Matching m) (i : Fin (2 * m)) : Circle a b :=
  pairOrbit a.σ b.σ i

@[simp] theorem circle_left (a b : Matching m) (i : Fin (2 * m)) :
    circle a b (a.σ i) = circle a b i :=
  pairOrbit_apply_of_mem a.σ b.σ (left_mem_closure _ _) i

@[simp] theorem circle_right (a b : Matching m) (i : Fin (2 * m)) :
    circle a b (b.σ i) = circle a b i :=
  pairOrbit_apply_of_mem a.σ b.σ (right_mem_closure _ _) i

open Classical in
/-- The reference point at which the circle's orientation is read. -/
def leftmost (a b : Matching m) (c : Circle a b) : Fin (2 * m) :=
  (Finset.univ.filter fun i => circle a b i = c).min'
    ⟨c.out, Finset.mem_filter.2 ⟨Finset.mem_univ _, pairOrbit_out _ _ _⟩⟩

@[simp] theorem circle_leftmost (a b : Matching m) (c : Circle a b) :
    circle a b (leftmost a b c) = c := by
  classical
  unfold leftmost
  exact (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter fun i : Fin (2 * m) => circle a b i = c) _)).2

/-- The two feet of a cup carry opposite symbols in an oriented matching. -/
theorem member_mate_iff (a : Matching m) {w : Weight m}
    (h : (CupDiagram.ofMatching a).Oriented w) (i : Fin (2 * m)) :
    a.σ i ∈ w.val ↔ i ∉ w.val := by
  rcases lt_or_gt_of_ne (a.noFix i) with hlt | hgt
  · have hl : a.σ i < (CupDiagram.ofMatching a).mate (a.σ i) := by
      simpa only [CupDiagram.ofMatching, a.invol] using hlt
    simpa only [CupDiagram.ofMatching, a.invol] using h.1 (a.σ i) hl
  · have hr : i ∈ w.val ↔ a.σ i ∉ w.val := h.1 i hgt
    tauto

private theorem down_card (a : Matching m) (s : Finset (Fin (2 * m)))
    (h : ∀ i, a.σ i ∈ s ↔ i ∉ s) : s.card = m := by
  classical
  let e : {i // i ∈ s} ≃ {i // i ∉ s} :=
    { toFun := fun i => ⟨a.σ i, mt (h i).1 (not_not_intro i.property)⟩
      invFun := fun i => ⟨a.σ i, (h i).2 i.property⟩
      left_inv := fun i => Subtype.ext (a.invol i)
      right_inv := fun i => Subtype.ext (a.invol i) }
  have he := Fintype.card_congr e
  have hc := Fintype.card_subtype_compl (fun i => i ∈ s)
  rw [Fintype.card_fin, Fintype.card_coe] at hc
  rw [Fintype.card_coe] at he
  omega

/-- Down symbols relative to the parity of the leftmost vertex on each circle. -/
def Down (a b : Matching m) (dotted : Finset (Circle a b)) (i : Fin (2 * m)) : Prop :=
  Even i.val ↔ (Even (leftmost a b (circle a b i)).val ↔ circle a b i ∉ dotted)

private theorem down_mate_left (a b : Matching m) (d : Finset (Circle a b)) (i : Fin (2 * m)) :
    Down a b d (a.σ i) ↔ ¬ Down a b d i := by
  rw [Down, circle_left, a.even_apply_iff, Down]
  tauto

private theorem down_mate_right (a b : Matching m) (d : Finset (Circle a b)) (i : Fin (2 * m)) :
    Down a b d (b.σ i) ↔ ¬ Down a b d i := by
  rw [Down, circle_right, b.even_apply_iff, Down]
  tauto

open Classical in
/-- Orient exactly the chosen circles clockwise, keeping the other circles anticlockwise. -/
def orientCircles (a b : Matching m) (d : Finset (Circle a b)) :
    HomDiagram (.ofMatching a) (.ofMatching b) :=
  let s := Finset.univ.filter (Down a b d)
  have hleft (i) : a.σ i ∈ s ↔ i ∉ s := by
    simpa [s] using down_mate_left a b d i
  have hright (i) : b.σ i ∈ s ↔ i ∉ s := by
    simpa [s] using down_mate_right a b d i
  ⟨⟨s, down_card a s hleft⟩,
    ⟨fun i _ => by simpa [CupDiagram.ofMatching] using (not_congr (hleft i)).symm,
      fun i _ hi => (a.noFix i hi).elim⟩,
    ⟨fun i _ => by simpa [CupDiagram.ofMatching] using (not_congr (hright i)).symm,
      fun i _ hi => (b.noFix i hi).elim⟩⟩

@[simp] theorem mem_orientCircles (a b : Matching m) (d : Finset (Circle a b)) (i : Fin (2 * m)) :
    i ∈ (orientCircles a b d).val.val ↔ Down a b d i := by
  classical
  simp [orientCircles]

open Classical in
/-- The clockwise circles of an oriented diagram, read at their leftmost vertices. -/
def clockwiseCircles {a b : Matching m} (x : HomDiagram (.ofMatching a) (.ofMatching b)) :
    Finset (Circle a b) :=
  letI := Fintype.ofFinite (Circle a b)
  Finset.univ.filter fun c => leftmost a b c ∉ x.val.val

@[simp] theorem mem_clockwiseCircles {a b : Matching m}
    (x : HomDiagram (.ofMatching a) (.ofMatching b)) (c : Circle a b) :
    c ∈ clockwiseCircles x ↔ leftmost a b c ∉ x.val.val := by
  classical
  simp [clockwiseCircles]

/-- Choosing the clockwise circles and reading them at their left ends are inverse operations. -/
theorem clockwiseCircles_orientCircles (a b : Matching m) (d : Finset (Circle a b)) :
    clockwiseCircles (orientCircles a b d) = d := by
  ext c
  rw [mem_clockwiseCircles, mem_orientCircles, Down, circle_leftmost]
  tauto

private theorem parity_relative_const {a b : Matching m}
    (x : HomDiagram (.ofMatching a) (.ofMatching b)) {i j : Fin (2 * m)}
    (h : circle a b i = circle a b j) :
    (Even i.val ↔ i ∈ x.val.val) ↔ (Even j.val ↔ j ∈ x.val.val) := by
  obtain ⟨g, hg, rfl⟩ := (pairOrbit_eq_iff a.σ b.σ).1 h
  have hp : ∀ g ∈ Subgroup.closure {a.σ, b.σ}, ∀ j : Fin (2 * m),
      (Even (g j).val ↔ g j ∈ x.val.val) ↔ (Even j.val ↔ j ∈ x.val.val) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      intro j
      rcases Set.mem_insert_iff.1 h with rfl | h
      · rw [a.even_apply_iff, member_mate_iff a x.property.1]
        tauto
      · obtain rfl := Set.mem_singleton_iff.1 h
        rw [b.even_apply_iff, member_mate_iff b x.property.2]
        tauto
    | one => exact fun _ => Iff.rfl
    | mul g h _ _ pg ph => exact fun j => (pg (h j)).trans (ph j)
    | inv g _ pg => exact fun j => by simpa using (pg (g⁻¹ j)).symm
  exact hp g hg j

/-- Every oriented all-cup Hom diagram is recovered from its clockwise circles. -/
theorem orientCircles_clockwiseCircles {a b : Matching m}
    (x : HomDiagram (.ofMatching a) (.ofMatching b)) :
    orientCircles a b (clockwiseCircles x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  ext i
  rw [mem_orientCircles, Down, mem_clockwiseCircles, not_not]
  have h := parity_relative_const x (circle_leftmost a b (circle a b i)).symm
  tauto

/-- The all-cup diagram indices are exactly the subsets of circles in the actual matching
closure. This uses the leftmost-vertex convention of Brundan–Stroppel I, §2 (X 3984–3996). -/
def closedDiagramEquiv (a b : Matching m) :
    Finset (Circle a b) ≃ HomDiagram (.ofMatching a) (.ofMatching b) :=
  ⟨orientCircles a b, clockwiseCircles, clockwiseCircles_orientCircles a b,
    orientCircles_clockwiseCircles⟩

@[simp] theorem closedDiagramEquiv_apply (a b : Matching m) (S : Finset (Circle a b)) :
    closedDiagramEquiv a b S = orientCircles a b S := by
  unfold closedDiagramEquiv
  rfl

/-- The leftmost vertex of a circle precedes every vertex on that circle. -/
theorem leftmost_le (a b : Matching m) (i : Fin (2 * m)) :
    leftmost a b (circle a b i) ≤ i := by
  classical
  unfold leftmost
  exact Finset.min'_le (Finset.univ.filter fun j : Fin (2 * m) => circle a b j = circle a b i) _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)

theorem mem_orientCircles_empty (a b : Matching m) (i : Fin (2 * m)) :
    i ∈ (orientCircles a b ∅).val.val ↔
      (Even i.val ↔ Even (leftmost a b (circle a b i)).val) := by
  rw [mem_orientCircles, Down]
  simp

theorem circle_eq_pairOrbit (a b : Matching m) (i : Fin (2 * m)) :
    circle a b i = pairOrbit a.σ b.σ i := by
  unfold circle
  rfl

theorem down_iff (a b : Matching m) (d : Finset (Circle a b)) (i : Fin (2 * m)) :
    Down a b d i ↔
      (Even i.val ↔ (Even (leftmost a b (circle a b i)).val ↔ circle a b i ∉ d)) := by
  unfold Down
  rfl

end ExoticS4.Gl2.BrundanStroppel
