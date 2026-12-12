/- Finite tables of diagrams (F l.1194–1198, 1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder

/-!
# Tables of diagrams

A table records the first smoothing and the crossings of a diagram by lists of numbers. Tables are
compatible with disjoint unions, gluing and closing, so reorderings of explicit diagrams reduce to
decidable conditions on numbers.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open Equiv

/-- A numbering of a finite type. -/
structure Numbering (A : Type) (n : ℕ) where
  /-- The number of an element. -/
  code : A → ℕ
  lt : ∀ x, code x < n
  injective : Function.Injective code
  surjective : ∀ i < n, ∃ x, code x = i

/-- A list of numbers describes a bijection. -/
def IsIndexing (n m : ℕ) (p : List ℕ) : Prop :=
  (∀ i < n, p.getD i 0 < m ∧ p.idxOf (p.getD i 0) = i) ∧
    ∀ j < m, p.idxOf j < n ∧ p.getD (p.idxOf j) 0 = j

instance (n m : ℕ) (p : List ℕ) : Decidable (IsIndexing n m p) :=
  inferInstanceAs (Decidable (_ ∧ _))

namespace Numbering

variable {A B : Type} {n m : ℕ}

/-- The numbering of a disjoint union. -/
def sum (a : Numbering A n) (b : Numbering B m) : Numbering (A ⊕ B) (n + m) where
  code := Sum.elim a.code fun y => n + b.code y
  lt
    | .inl x => Nat.lt_add_right m (a.lt x)
    | .inr y => Nat.add_lt_add_left (b.lt y) n
  injective := by
    rintro (x | x) (y | y) h
    · exact congrArg _ (a.injective h)
    · exact absurd h (by have := a.lt x; simp only [Sum.elim_inl, Sum.elim_inr]; omega)
    · exact absurd h (by have := a.lt y; simp only [Sum.elim_inl, Sum.elim_inr]; omega)
    · exact congrArg _ (b.injective (Nat.add_left_cancel h))
  surjective i hi := by
    by_cases h : i < n
    · obtain ⟨x, hx⟩ := a.surjective i h
      exact ⟨.inl x, hx⟩
    · obtain ⟨y, hy⟩ := b.surjective (i - n) (by omega)
      exact ⟨.inr y, by simp only [Sum.elim_inr, hy]; omega⟩

/-- The numbering with one more element, which comes last. -/
def option (a : Numbering A n) : Numbering (Option A) (n + 1) where
  code x := x.elim n a.code
  lt
    | none => Nat.lt_succ_self n
    | some x => Nat.lt_succ_of_lt (a.lt x)
  injective := by
    rintro (_ | x) (_ | y) h
    · rfl
    · exact absurd h (a.lt y).ne'
    · exact absurd h (a.lt x).ne
    · exact congrArg _ (a.injective h)
  surjective i hi := by
    by_cases h : i < n
    · obtain ⟨x, hx⟩ := a.surjective i h
      exact ⟨some x, hx⟩
    · exact ⟨none, by simp only [Option.elim]; omega⟩

theorem exists_equiv (a : Numbering A n) (b : Numbering B m) {p : List ℕ}
    (h : IsIndexing n m p) : ∃ e : A ≃ B, ∀ x, b.code (e x) = p.getD (a.code x) 0 := by
  choose f hf using fun x => b.surjective _ (h.1 _ (a.lt x)).1
  refine ⟨Equiv.ofBijective f ⟨fun x y hxy => a.injective ?_, fun y => ?_⟩, hf⟩
  · rw [← (h.1 _ (a.lt x)).2, ← (h.1 _ (a.lt y)).2, ← hf, ← hf, hxy]
  · obtain ⟨x, hx⟩ := a.surjective _ (h.2 _ (b.lt y)).1
    exact ⟨x, b.injective (by rw [hf, hx, (h.2 _ (b.lt y)).2])⟩

/-- The bijection of two numbered types given by a list. -/
def equiv (a : Numbering A n) (b : Numbering B m) {p : List ℕ} (h : IsIndexing n m p) : A ≃ B :=
  (a.exists_equiv b h).choose

theorem code_equiv (a : Numbering A n) (b : Numbering B m) {p : List ℕ} (h : IsIndexing n m p)
    (x : A) : b.code (a.equiv b h x) = p.getD (a.code x) 0 :=
  (a.exists_equiv b h).choose_spec x

/-- The usual numbering of two elements. -/
def bool : Numbering Bool 2 where
  code := Bool.toNat
  lt := Bool.toNat_lt
  injective := by decide
  surjective := by decide

/-- The usual numbering of `Fin n`. -/
def fin (n : ℕ) : Numbering (Fin n) n where
  code := Fin.val
  lt := Fin.isLt
  injective := Fin.val_injective
  surjective i hi := ⟨⟨i, hi⟩, rfl⟩

/-- The same numbering, with another name for the number of elements. -/
def cast (a : Numbering A n) (h : n = m) : Numbering A m where
  code := a.code
  lt x := h ▸ a.lt x
  injective := a.injective
  surjective i hi := a.surjective i (h ▸ hi)

end Numbering

theorem Numbering.getD_left {A : Type} {l m : List A} {i : ℕ} (a : A) (h : i < l.length) :
    (l ++ m).getD i a = l.getD i a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem Numbering.getD_right {A : Type} (l m : List A) (i : ℕ) (a : A) :
    (l ++ m).getD (l.length + i) a = m.getD i a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem Numbering.getD_map {A B : Type} {l : List A} (f : A → B) {i : ℕ} (a : A) (b : B)
    (h : i < l.length) : (l.map f).getD i b = f (l.getD i a) := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The first smoothing and the crossings of a diagram, by numbers. -/
structure TableData where
  /-- The successors of the arcs. -/
  next : List ℕ
  /-- The arcs at the outgoing ends. -/
  out : List ℕ
  /-- The first arcs of the crossings. -/
  fst : List ℕ
  /-- The second arcs of the crossings. -/
  snd : List ℕ
  /-- The degrees of the first smoothings. -/
  base : List ℤ
  /-- The quantum shift. -/
  shift : ℤ

namespace TableData

/-- The data of a disjoint union. -/
def tensor (d e : TableData) : TableData where
  next := d.next ++ e.next.map (d.next.length + ·)
  out := d.out ++ e.out.map (d.next.length + ·)
  fst := d.fst ++ e.fst.map (d.next.length + ·)
  snd := d.snd ++ e.snd.map (d.next.length + ·)
  base := d.base ++ e.base
  shift := d.shift + e.shift

/-- The data after changing the pairing of the ends. -/
def reglue (d : TableData) (p : List ℕ) : TableData where
  next := (List.range d.next.length).map fun i => d.next.getD
    (if d.out.idxOf i < d.out.length then d.out.getD (p.getD (d.out.idxOf i) 0) 0 else i) 0
  out := d.out
  fst := d.fst
  snd := d.snd
  base := d.base
  shift := d.shift

/-- The data after keeping the listed ends. -/
def close (d : TableData) (q : List ℕ) : TableData where
  next := d.next
  out := q.map (d.out.getD · 0)
  fst := d.fst
  snd := d.snd
  base := d.base
  shift := d.shift

/-- The data of a subdivision. -/
structure Fine where
  /-- The successors of the arcs. -/
  next : List ℕ
  /-- The arcs at the outgoing ends. -/
  out : List ℕ
  /-- The new arcs at the tails of the old arcs. -/
  tail : List ℕ

/-- No subdivision. -/
def fine (d : TableData) : Fine := ⟨d.next, d.out, List.range d.next.length⟩

/-- Insert an arc at the tail of an old arc. -/
def Fine.insert (f : Fine) (a : ℕ) : Fine :=
  let t := f.tail.getD a 0
  let move := fun x => if x = t then f.next.length else x
  ⟨f.next.map move ++ [t], f.out, f.tail.map move⟩

/-- Insert arcs at the tails of the listed arcs. -/
def Fine.insertAll (f : Fine) (l : List ℕ) : Fine := l.foldl Fine.insert f

/-- The conditions for a reordering, with arcs inserted at `l` and `r`, and with the bijections
`p` of the arcs and `q` of the crossings. -/
def Reorders (d e : TableData) (l r p q : List ℕ) : Prop :=
  let f := d.fine.insertAll l
  let g := e.fine.insertAll r
  (∀ a ∈ l, a < d.next.length) ∧ (∀ a ∈ r, a < e.next.length) ∧
  IsIndexing f.next.length g.next.length p ∧ IsIndexing d.fst.length e.fst.length q ∧
  (∀ i < f.next.length, g.next.getD (p.getD i 0) 0 = p.getD (f.next.getD i 0) 0) ∧
  g.out = f.out.map (p.getD · 0) ∧ d.shift = e.shift ∧
  (∀ c < d.fst.length, s(g.tail.getD (e.fst.getD (q.getD c 0) 0) 0,
      g.tail.getD (e.snd.getD (q.getD c 0) 0) 0) =
    s(p.getD (f.tail.getD (d.fst.getD c 0) 0) 0, p.getD (f.tail.getD (d.snd.getD c 0) 0) 0)) ∧
  ∀ c < d.fst.length, e.base.getD (q.getD c 0) 0 = d.base.getD c 0

instance (d e : TableData) (l r p q : List ℕ) : Decidable (d.Reorders e l r p q) := by
  unfold Reorders
  infer_instance

end TableData

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C C' : Type}

/-- Numbers for the arcs, the ends and the crossings of a diagram with the given data. -/
structure Diagram.Table (D : Diagram P k C) (d : TableData) where
  /-- The numbers of the arcs. -/
  arc : Numbering D.smoothing.E d.next.length
  /-- The numbers of the ends. -/
  port : Numbering C d.out.length
  /-- The numbers of the crossings. -/
  crossing : Numbering D.Crossing d.fst.length
  snd_length : d.snd.length = d.fst.length
  base_length : d.base.length = d.fst.length
  next_eq : ∀ x, arc.code (D.smoothing.web.next x) = d.next.getD (arc.code x) 0
  out_eq : ∀ c, arc.code (D.smoothing.web.out c) = d.out.getD (port.code c) 0
  fst_eq : ∀ c, arc.code (D.pair c).1 = d.fst.getD (crossing.code c) 0
  snd_eq : ∀ c, arc.code (D.pair c).2 = d.snd.getD (crossing.code c) 0
  base_eq : ∀ c, D.base c = d.base.getD (crossing.code c) 0
  shift_eq : D.smoothing.shift = d.shift

namespace Diagram.Table

/-- The table of a web without crossings. -/
def flat {X : FoamCat P k C} {next out : List ℕ} (arc : Numbering X.E next.length)
    (port : Numbering C out.length)
    (hn : ∀ x, arc.code (X.web.next x) = next.getD (arc.code x) 0)
    (ho : ∀ c, arc.code (X.web.out c) = out.getD (port.code c) 0) :
    (Diagram.flat X).Table ⟨next, out, [], [], [], X.shift⟩ where
  arc := arc
  port := port
  crossing := ⟨Empty.elim, fun x => x.elim, fun x => x.elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  snd_length := rfl
  base_length := rfl
  next_eq := hn
  out_eq := ho
  fst_eq c := Empty.elim c
  snd_eq c := Empty.elim c
  base_eq c := Empty.elim c
  shift_eq := rfl

/-- The numbering of one element. -/
def unit : Numbering Unit 1 :=
  ⟨fun _ => 0, fun _ => Nat.one_pos, fun _ _ _ => rfl, fun _ h => ⟨(), (Nat.lt_one_iff.mp h).symm⟩⟩

/-- The table of a positive crossing. -/
def positive {X : FoamCat P k C} {a b : X.E} (h : a ≠ b) {next out : List ℕ}
    (arc : Numbering X.E next.length) (port : Numbering C out.length)
    (hn : ∀ x, arc.code (X.web.next x) = next.getD (arc.code x) 0)
    (ho : ∀ c, arc.code (X.web.out c) = out.getD (port.code c) 0) :
    (Diagram.positive X a b h).Table
      ⟨next, out, [arc.code a], [arc.code b], [-1], X.shift + -1⟩ where
  arc := arc
  port := port
  crossing := unit
  snd_length := rfl
  base_length := rfl
  next_eq := hn
  out_eq := ho
  fst_eq _ := rfl
  snd_eq _ := rfl
  base_eq _ := rfl
  shift_eq := rfl

/-- The table of a negative crossing. -/
def negative {X : FoamCat P k C} {a b : X.E} (h : a ≠ b) {next out : List ℕ}
    (arc : Numbering X.E next.length) (port : Numbering C out.length)
    (hn : ∀ x, arc.code (X.web.next x) = next.getD (arc.code x) 0)
    (ho : ∀ c, arc.code (X.web.out c) = out.getD (port.code c) 0) :
    (Diagram.negative X a b h).Table
      ⟨next, out, [arc.code a], [arc.code b], [0], X.shift⟩ where
  arc := arc
  port := port
  crossing := unit
  snd_length := rfl
  base_length := rfl
  next_eq := hn
  out_eq := ho
  fst_eq _ := rfl
  snd_eq _ := rfl
  base_eq _ := rfl
  shift_eq := rfl

/-- The table of a disjoint union. -/
def tensor {D : Diagram P k C} {E : Diagram P k C'} {d e : TableData} (T : D.Table d)
    (U : E.Table e) : (D.tensor E).Table (d.tensor e) where
  arc := (T.arc.sum U.arc).cast (by simp [TableData.tensor])
  port := (T.port.sum U.port).cast (by simp [TableData.tensor])
  crossing := (T.crossing.sum U.crossing).cast (by simp [TableData.tensor])
  snd_length := by simp [TableData.tensor, T.snd_length, U.snd_length]
  base_length := by simp [TableData.tensor, T.base_length, U.base_length]
  next_eq
    | .inl x => (T.next_eq x).trans (Numbering.getD_left 0 (T.arc.lt x)).symm
    | .inr x => (congrArg (d.next.length + ·) (U.next_eq x)).trans
        ((Numbering.getD_right _ _ _ _).trans (Numbering.getD_map _ 0 0 (U.arc.lt x))).symm
  out_eq
    | .inl x => (T.out_eq x).trans (Numbering.getD_left 0 (T.port.lt x)).symm
    | .inr x => (congrArg (d.next.length + ·) (U.out_eq x)).trans
        ((Numbering.getD_right _ _ _ _).trans (Numbering.getD_map _ 0 0 (U.port.lt x))).symm
  fst_eq
    | .inl x => (T.fst_eq x).trans (Numbering.getD_left 0 (T.crossing.lt x)).symm
    | .inr x => (congrArg (d.next.length + ·) (U.fst_eq x)).trans
        ((Numbering.getD_right _ _ _ _).trans (Numbering.getD_map _ 0 0 (U.crossing.lt x))).symm
  snd_eq
    | .inl x => (T.snd_eq x).trans
        (Numbering.getD_left 0 ((T.crossing.lt x).trans_eq T.snd_length.symm)).symm
    | .inr x => by
      refine (congrArg (d.next.length + ·) (U.snd_eq x)).trans (Eq.symm ?_)
      change (d.snd ++ e.snd.map _).getD (d.fst.length + U.crossing.code x) 0 = _
      rw [← T.snd_length, Numbering.getD_right]
      exact Numbering.getD_map _ 0 0 ((U.crossing.lt x).trans_eq U.snd_length.symm)
  base_eq
    | .inl x => (T.base_eq x).trans
        (Numbering.getD_left 0 ((T.crossing.lt x).trans_eq T.base_length.symm)).symm
    | .inr x => by
      refine (U.base_eq x).trans (Eq.symm ?_)
      change (d.base ++ e.base).getD (d.fst.length + U.crossing.code x) 0 = _
      rw [← T.base_length, Numbering.getD_right]
  shift_eq := congrArg₂ (· + ·) T.shift_eq U.shift_eq

private theorem idxOf_out {D : Diagram P k C} {d : TableData} (T : D.Table d) (c : C) :
    d.out.idxOf (T.arc.code (D.smoothing.web.out c)) = T.port.code c := by
  have hn : d.out.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j h
    obtain ⟨a, ha⟩ := T.port.surjective i i.isLt
    obtain ⟨b, hb⟩ := T.port.surjective j j.isLt
    have key (a : C) (i : Fin d.out.length) (ha : T.port.code a = i) :
        T.arc.code (D.smoothing.web.out a) = d.out.get i := by
      rw [T.out_eq, ha]
      simp
    have h' := T.arc.injective ((key a i ha).trans (h.trans (key b j hb).symm))
    exact Fin.ext (ha.symm.trans
      ((congrArg T.port.code (D.smoothing.web.out.injective h')).trans hb))
  rw [T.out_eq, List.getD_eq_getElem _ _ (T.port.lt c)]
  exact hn.idxOf_getElem _ _

/-- The table after changing the pairing of the ends. -/
def reglue {D : Diagram P k C} {d : TableData} (T : D.Table d) (θ : Perm C) (p : List ℕ)
    (h : ∀ c, T.port.code (θ c) = p.getD (T.port.code c) 0) :
    (Diagram.reglue θ D).Table (d.reglue p) where
  arc := T.arc.cast (by simp [TableData.reglue])
  port := T.port
  crossing := T.crossing
  snd_length := T.snd_length
  base_length := T.base_length
  next_eq x := by
    have hx : ((List.range d.next.length).map fun i => d.next.getD (if d.out.idxOf i < d.out.length
        then d.out.getD (p.getD (d.out.idxOf i) 0) 0 else i) 0).getD (T.arc.code x) 0 = _ :=
      Numbering.getD_map _ 0 0 (by simpa using T.arc.lt x)
    refine Eq.trans ?_ hx.symm
    have hr : (List.range d.next.length).getD (T.arc.code x) 0 = T.arc.code x := by
      rw [List.getD_eq_getElem _ _ (by simpa using T.arc.lt x), List.getElem_range]
    rw [hr]
    clear hx hr
    change D.smoothing.E at x
    change T.arc.code ((D.smoothing.web.reglue θ).next x) = _
    by_cases hc : x ∈ Set.range D.smoothing.web.out
    · obtain ⟨c, rfl⟩ := hc
      rw [Web.reglue_next_out, T.idxOf_out, ite_eq_left (T.port.lt c), ← h, ← T.out_eq, T.next_eq]
    · rw [Web.reglue_next_of_notMem _ _ hc, ite_eq_right, T.next_eq]
      rw [List.idxOf_lt_length_iff]
      intro hm
      obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.mp hm
      obtain ⟨c, hc'⟩ := T.port.surjective i hi
      refine hc ⟨c, T.arc.injective ?_⟩
      rw [T.out_eq, hc', List.getD_eq_getElem _ _ hi, hx]
  out_eq := T.out_eq
  fst_eq := T.fst_eq
  snd_eq := T.snd_eq
  base_eq := T.base_eq
  shift_eq := T.shift_eq

/-- The table after keeping the listed ends. -/
def close {D : Diagram P k C} {d : TableData} (T : D.Table d) (f : C' ↪ C) (q : List ℕ)
    (a : Numbering C' q.length) (h : ∀ c, T.port.code (f c) = q.getD (a.code c) 0) :
    (Diagram.close f D).Table (d.close q) where
  arc := T.arc
  port := a.cast (by simp [TableData.close])
  crossing := T.crossing
  snd_length := T.snd_length
  base_length := T.base_length
  next_eq := T.next_eq
  out_eq c := (T.out_eq (f c)).trans ((congrArg (d.out.getD · 0) (h c)).trans
    (Numbering.getD_map (d.out.getD · 0) 0 0 (a.lt c)).symm)
  fst_eq := T.fst_eq
  snd_eq := T.snd_eq
  base_eq := T.base_eq
  shift_eq := T.shift_eq

end Diagram.Table

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Numbers for the arcs of a subdivision with the given data. -/
structure FoamCat.Refinement.Table {X : FoamCat P k C} (r : X.Refinement) {n m : ℕ}
    (a : Numbering X.E n) (b : Numbering C m) (f : TableData.Fine) where
  /-- The numbers of the new arcs. -/
  arc : Numbering r.obj.E f.next.length
  tail_length : f.tail.length = n
  out_length : f.out.length = m
  next_eq : ∀ x, arc.code (r.obj.web.next x) = f.next.getD (arc.code x) 0
  out_eq : ∀ c, arc.code (r.obj.web.out c) = f.out.getD (b.code c) 0
  tail_eq : ∀ x, arc.code (r.tail x) = f.tail.getD (a.code x) 0

namespace FoamCat.Refinement

variable {X : FoamCat P k C} {n m : ℕ} {a : Numbering X.E n} {b : Numbering C m}

/-- Subdivision preserves the quantum shift. -/
theorem shift_obj (r : X.Refinement) : r.obj.shift = X.shift := by
  simpa [surgeries] using (r.recut []).shift_eq.symm

theorem recutTail_eq {E : Type} [DecidableEq E] (c x : E) :
    Web.recutTail c x = if x = c then none else some x := by
  by_cases h : x = c
  · simp [Web.recutTail, h]
  · simp [Web.recutTail, swap_apply_def, h]

/-- The table after inserting one arc. -/
def Table.insert {r : X.Refinement} {f : TableData.Fine} (T : r.Table a b f) (x : X.E) :
    (r.insert (r.tail x)).Table a b (f.insert (a.code x)) := by
  have hmove (y : r.obj.E) : (T.arc.option).code (Web.recutTail (r.tail x) y) =
      if T.arc.code y = f.tail.getD (a.code x) 0 then f.next.length else T.arc.code y := by
    rw [recutTail_eq, ← T.tail_eq]
    by_cases h : y = r.tail x
    · rw [ite_eq_left h, ite_eq_left (congrArg _ h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right fun h' => h (T.arc.injective h')]
      rfl
  exact
  { arc := T.arc.option.cast (by simp [TableData.Fine.insert])
    tail_length := by simp [TableData.Fine.insert, T.tail_length]
    out_length := T.out_length
    next_eq := fun y => by
      cases y with
      | none =>
        have h₁ : (r.obj.subdivide (r.tail x)).web.next none = some (r.tail x) := by
          simp [FoamCat.subdivide, Web.subdivide, Web.surgery, Web.addCircle]
        refine (congrArg T.arc.option.code h₁).trans ((T.tail_eq x).trans (Eq.symm ?_))
        have h := Numbering.getD_right (f.next.map fun y =>
          if y = f.tail.getD (a.code x) 0 then f.next.length else y) [f.tail.getD (a.code x) 0] 0 0
        rw [List.length_map] at h
        exact h
      | some y =>
        refine (hmove (r.obj.web.next y)).trans (Eq.symm ?_)
        refine (Numbering.getD_left 0 ((T.arc.lt y).trans_eq (List.length_map _).symm)).trans
          ((Numbering.getD_map _ 0 0 (T.arc.lt y)).trans ?_)
        rw [← T.next_eq]
    out_eq := T.out_eq
    tail_eq := fun y => by
      refine (hmove (r.tail y)).trans (Eq.symm ?_)
      refine (Numbering.getD_map _ 0 0 ((a.lt y).trans_eq T.tail_length.symm)).trans ?_
      rw [← T.tail_eq] }

/-- The same table, with another expression for the data. -/
def Table.ofEq {r : X.Refinement} {f g : TableData.Fine} (T : r.Table a b f) (h : f = g) :
    r.Table a b g := h ▸ T

/-- The subdivision at the listed arcs, with the computed data. -/
def Table.insertAll {r : X.Refinement} {f : TableData.Fine} (T : r.Table a b f) :
    (l : List ℕ) → (∀ i ∈ l, i < n) → Σ s : X.Refinement, s.Table a b (f.insertAll l)
  | [], _ => ⟨r, T⟩
  | i :: l, hl =>
    have h := a.surjective i (hl i List.mem_cons_self)
    ((T.insert h.choose).ofEq (congrArg f.insert h.choose_spec)).insertAll l
      fun j hj => hl j (List.mem_cons_of_mem _ hj)

end FoamCat.Refinement

namespace Diagram.Table

variable {D E : Diagram P k C} {d e : TableData}

/-- The table without subdivision. -/
def fine (T : D.Table d) :
    (FoamCat.Refinement.refl D.smoothing).Table T.arc T.port d.fine where
  arc := T.arc
  tail_length := List.length_range
  out_length := rfl
  next_eq := T.next_eq
  out_eq := T.out_eq
  tail_eq x := by
    have h : T.arc.code x < (List.range d.next.length).length := by simpa using T.arc.lt x
    exact ((List.getD_eq_getElem _ _ h).trans (List.getElem_range h)).symm

/-- The reordering given by decidable conditions on the tables of two diagrams. -/
def reordering (T : D.Table d) (U : E.Table e) (hport : ∀ c, T.port.code c = U.port.code c)
    {l r p q : List ℕ} (h : d.Reorders e l r p q) : D.Reordering E :=
  let L := T.fine.insertAll l h.1
  let Q := U.fine.insertAll r h.2.1
  { left := L.1
    right := Q.1
    arc := L.2.arc.equiv Q.2.arc h.2.2.1
    smoothing := by
      have harc := L.2.arc.code_equiv Q.2.arc h.2.2.1
      have ⟨hnext, hout, hshift, _⟩ := h.2.2.2.2
      refine (relabel_eq_iff _).mpr
        ⟨fun x => Q.2.arc.injective ?_, fun c => Q.2.arc.injective ?_, ?_⟩
      · rw [Q.2.next_eq, harc, harc, L.2.next_eq]
        exact hnext _ (L.2.arc.lt x)
      · rw [Q.2.out_eq, harc, L.2.out_eq, hout, ← hport]
        exact Numbering.getD_map _ 0 0 ((T.port.lt c).trans_eq L.2.out_length.symm)
      · rw [L.1.shift_obj, Q.1.shift_obj, T.shift_eq, U.shift_eq, hshift]
    crossing := T.crossing.equiv U.crossing h.2.2.2.1
    pair := fun c => by
      have harc := L.2.arc.code_equiv Q.2.arc h.2.2.1
      have hs := h.2.2.2.2.2.2.2.1 _ (T.crossing.lt c)
      rw [← T.crossing.code_equiv U.crossing h.2.2.2.1, ← U.fst_eq, ← U.snd_eq,
        ← Q.2.tail_eq, ← Q.2.tail_eq, ← T.fst_eq, ← T.snd_eq, ← L.2.tail_eq,
        ← L.2.tail_eq, ← harc, ← harc] at hs
      exact Sym2.map.injective Q.2.arc.injective hs
    base := fun c => by
      rw [U.base_eq, T.crossing.code_equiv U.crossing h.2.2.2.1, T.base_eq]
      exact h.2.2.2.2.2.2.2.2 _ (T.crossing.lt c) }

/-- The bijection of the crossings is the given one. -/
theorem code_crossing (T : D.Table d) (U : E.Table e)
    (hport : ∀ c, T.port.code c = U.port.code c) {l r p q : List ℕ} (h : d.Reorders e l r p q)
    (c : D.Crossing) : U.crossing.code ((T.reordering U hport h).crossing c) =
      q.getD (T.crossing.code c) 0 := T.crossing.code_equiv U.crossing h.2.2.2.1 c

end Diagram.Table
end ExoticS4.Gl2.Tangle
