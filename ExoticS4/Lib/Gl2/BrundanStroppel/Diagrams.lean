module

public import ExoticS4.Lib.Gl2.BrundanStroppel.CupWeights

/-!
# Oriented cup and cap diagrams for the balanced extended block

A fixed point of the cup involution is a ray. The noncrossing condition includes the
requirement that a ray does not lie inside a cup. An oriented Hom diagram has a common
middle weight for its bottom cups and reflected top caps. The combinatorial basis and its
grading are those of Brundan–Stroppel I, §2 and (4.13), used in X 3982–3988.
-/

@[expose] public section

namespace ExoticS4.Gl2.BrundanStroppel

/-- Noncrossing cups and rays on the (2m) vertices of the balanced block. -/
@[ext]
structure CupDiagram (m : ℕ) where
  /-- The partner of a vertex, with fixed points for rays. -/
  mate : Fin (2 * m) → Fin (2 * m)
  invol : Function.Involutive mate
  nested : ∀ i j, i < j → j < mate i → i < mate j ∧ mate j < mate i ∧ mate j ≠ j

namespace CupDiagram

variable {m : ℕ}

/-- The cup diagram attached to a closed matching has no rays (X 3984–3988). -/
def ofMatching (a : Matching m) : CupDiagram m where
  mate := a.σ
  invol := a.invol
  nested i j hij hj := ⟨(a.noncrossing i j hij hj).1, (a.noncrossing i j hij hj).2, a.noFix j⟩

/-- Each cup joins opposite labels; the rays, in order, are up symbols followed by down symbols
(Brundan–Stroppel I, §2). -/
def Oriented (a : CupDiagram m) (weight : Weight m) : Prop :=
  (∀ i, i < a.mate i → (i ∈ weight.val ↔ a.mate i ∉ weight.val)) ∧
  (∀ i j, a.mate i = i → a.mate j = j → i < j → i ∈ weight.val → j ∈ weight.val)

/-- The degree counts precisely the clockwise cups (Brundan–Stroppel I, (2.1)). -/
def degree (a : CupDiagram m) (weight : Weight m) : ℕ :=
  (Finset.univ.filter fun i => i < a.mate i ∧ i ∉ weight.val).card

/-- The all-cup diagram on its own weight has only anticlockwise cups (X 3984–3988). -/
theorem oriented_cupWeight (a : Matching m) : (ofMatching a).Oriented (cupWeight a) := by
  refine ⟨fun i hi => ?_, fun i _ hi => (a.noFix i hi).elim⟩
  simp only [ofMatching, mem_cupWeight, a.invol]
  exact ⟨fun _ => not_lt_of_ge hi.le, fun _ => hi⟩

/-- The weight of a matching gives quantum degree zero on its canonical cups
(Brundan–Stroppel I, (2.1), X 3984–3988). -/
theorem degree_cupWeight (a : Matching m) : (ofMatching a).degree (cupWeight a) = 0 := by
  simp [degree, ofMatching]

/-- If the degree is zero, each left cup endpoint is down. -/
theorem down_of_left_of_degree_zero (a : CupDiagram m) {w : Weight m}
    (h : a.degree w = 0) {i : Fin (2 * m)} (hi : i < a.mate i) : i ∈ w.val := by
  classical
  by_contra hw
  exact (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi, hw⟩⟩).ne' h

/-- A cup diagram admits only one degree-zero weight in a fixed block. The symbols on cups
are determined, and the balanced count forces the unique cut between up and down rays
(Brundan–Stroppel I, Lemma 2.2). -/
theorem weight_eq_of_degree_zero (a : CupDiagram m) {w v : Weight m}
    (hw : a.Oriented w) (hv : a.Oriented v) (hdw : a.degree w = 0) (hdv : a.degree v = 0) :
    w = v := by
  classical
  have hray {α β : Weight m} (ha : a.Oriented α) (hda : a.degree α = 0)
      (hdb : a.degree β = 0) (i : Fin (2 * m)) (hia : i ∈ α.val) (hib : i ∉ β.val) :
      a.mate i = i := by
    rcases lt_trichotomy (a.mate i) i with h | h | h
    · have hl : a.mate i < a.mate (a.mate i) := by simpa [a.invol i] using h
      have hno := (ha.1 _ hl).1 (a.down_of_left_of_degree_zero hda hl)
      exact (hno (by simpa [a.invol i] using hia)).elim
    · exact h
    · exact (hib (a.down_of_left_of_degree_zero hdb h)).elim
  have hcard : w.val.card = v.val.card := w.property.trans v.property.symm
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le _ hcard.ge
  intro i hi
  by_contra hni
  have hnsub : ¬ v.val ⊆ w.val := fun hs =>
    hni ((Finset.eq_of_subset_of_card_le hs hcard.le).symm ▸ hi)
  obtain ⟨j, hj, hnj⟩ := Finset.not_subset.1 hnsub
  rcases lt_trichotomy i j with h | rfl | h
  · exact hnj (hw.2 i j (hray hw hdw hdv i hi hni) (hray hv hdv hdw j hj hnj) h hi)
  · exact hni hj
  · exact hni (hv.2 j i (hray hv hdv hdw j hj hnj) (hray hw hdw hdv i hi hni) h hj)

end CupDiagram

variable {m : ℕ}

/-- The basis labels for fixed outer diagrams, with the top diagram read by reflection
(Brundan–Stroppel I, (4.13)). -/
def HomDiagram (a b : CupDiagram m) :=
  { weight : Weight m // a.Oriented weight ∧ b.Oriented weight }

namespace HomDiagram

/-- The middle weight determines the diagram for fixed outer cups and caps. -/
theorem weight_injective (a b : CupDiagram m) :
    Function.Injective (Subtype.val : HomDiagram a b → Weight m) := Subtype.val_injective

/-- The diagram's degree is the number of clockwise cups and caps (Brundan–Stroppel I, (2.1)). -/
def degree {a b : CupDiagram m} (d : HomDiagram a b) : ℕ :=
  a.degree d.val + b.degree d.val

/-- The identity label for a matching in the all-cup corner (X 3984–3988). -/
def matchingIdentity (a : Matching m) : HomDiagram (.ofMatching a) (.ofMatching a) :=
  ⟨cupWeight a, CupDiagram.oriented_cupWeight a, CupDiagram.oriented_cupWeight a⟩

@[simp] theorem degree_matchingIdentity (a : Matching m) : (matchingIdentity a).degree = 0 := by
  simp [matchingIdentity, degree, CupDiagram.degree_cupWeight]

end HomDiagram

end ExoticS4.Gl2.BrundanStroppel
