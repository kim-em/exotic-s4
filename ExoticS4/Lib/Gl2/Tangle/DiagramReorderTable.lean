/- Reorderings of explicit diagrams (F l.1194–1198, 1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder
public import ExoticS4.Lib.Gl2.Tangle.WebTable

/-!
# Reorderings from tables

For explicit diagrams a reordering is given by the positions of the inserted arcs and by the
bijections of the arcs and of the crossings. The conditions on these lists are decidable.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open Equiv

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C : Type}

/-- A list of numbers describes a bijection. -/
def IsIndexing (n m : ℕ) (p : List ℕ) : Prop :=
  (∀ i : Fin n, p.getD i 0 < m ∧ p.idxOf (p.getD i 0) = i) ∧
    ∀ j : Fin m, p.idxOf j.val < n ∧ p.getD (p.idxOf j.val) 0 = j

instance (n m : ℕ) (p : List ℕ) : Decidable (IsIndexing n m p) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The bijection described by a list of numbers. -/
def IsIndexing.equiv {n m : ℕ} {p : List ℕ} (h : IsIndexing n m p) : Fin n ≃ Fin m where
  toFun i := ⟨p.getD i 0, (h.1 i).1⟩
  invFun j := ⟨p.idxOf j.val, (h.2 j).1⟩
  left_inv i := Fin.ext (h.1 i).2
  right_inv j := Fin.ext (h.2 j).2

/-- A bijection between two listed types. -/
def listEquiv {A B : Type} [DecidableEq A] [DecidableEq B] {l : List A} {m : List B}
    (hl : l.Nodup) (hl' : ∀ x, x ∈ l) (hm : m.Nodup) (hm' : ∀ x, x ∈ m) {p : List ℕ}
    (h : IsIndexing l.length m.length p) : A ≃ B :=
  (hl.getEquivOfForallMemList l hl').symm.trans
    (h.equiv.trans (hm.getEquivOfForallMemList m hm'))

namespace Diagram

instance crossingDecidableEq {C : Type} : (D : Diagram P k C) → DecidableEq D.Crossing
  | .flat _ => inferInstanceAs (DecidableEq Empty)
  | .positive _ _ _ _ => inferInstanceAs (DecidableEq Unit)
  | .negative _ _ _ _ => inferInstanceAs (DecidableEq Unit)
  | .tensor D E =>
    have := crossingDecidableEq D
    have := crossingDecidableEq E
    inferInstanceAs (DecidableEq (D.Crossing ⊕ E.Crossing))
  | .reglue _ D => crossingDecidableEq D
  | .close _ D => crossingDecidableEq D

end Diagram

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

namespace FoamCat.Refinement

/-- Insert arcs at the tails of the listed arcs. -/
def insertAll {X : FoamCat P k C} (r : Refinement X) : List X.E → Refinement X
  | [] => r
  | a :: l => (r.insert (r.tail a)).insertAll l

/-- The table after inserting arcs. -/
def insertTable {X : FoamCat P k C} (r : Refinement X) (T : r.obj.web.Table) :
    (l : List X.E) → (r.insertAll l).obj.web.Table
  | [] => T
  | a :: l => insertTable (r.insert (r.tail a)) (T.subdivide (r.tail a)) l

end FoamCat.Refinement

namespace Diagram.Reordering

variable {D E : Diagram P k C}

/-- The arcs of a table at the given positions. -/
def pick {X : FoamCat P k C} (T : X.web.Table) (l : List ℕ) : List X.E :=
  l.filterMap fun i => T.arcs[i]?

/-- The subdivision at the given positions. -/
abbrev refine {X : FoamCat P k C} (T : X.web.Table) (l : List ℕ) : X.Refinement :=
  (FoamCat.Refinement.refl X).insertAll (pick T l)

/-- The table of the subdivision. -/
abbrev refineTable {X : FoamCat P k C} (T : X.web.Table) (l : List ℕ) :
    (refine T l).obj.web.Table := (FoamCat.Refinement.refl X).insertTable T (pick T l)

variable (T : D.smoothing.web.Table) (U : E.smoothing.web.Table) (l r p q : List ℕ)

/-- The bijection of the subdivided arcs with the given positions. -/
def arcOf (h : IsIndexing (refineTable T l).arcs.length (refineTable U r).arcs.length p) :
    (refine T l).obj.E ≃ (refine U r).obj.E :=
  listEquiv (refineTable T l).nodup_arcs (refineTable T l).mem_arcs
    (refineTable U r).nodup_arcs (refineTable U r).mem_arcs h

/-- The bijection of the crossings with the given positions. -/
def crossingOf (h : IsIndexing D.crossingList.length E.crossingList.length q) :
    D.Crossing ≃ E.Crossing :=
  listEquiv D.nodup_crossingList D.mem_crossingList E.nodup_crossingList E.mem_crossingList h

/-- The reordering given by tables of the two first smoothings. -/
def ofTables (hp : IsIndexing (refineTable T l).arcs.length (refineTable U r).arcs.length p)
    (hq : IsIndexing D.crossingList.length E.crossingList.length q)
    (hnext : ∀ x ∈ (refineTable T l).arcs, (refineTable U r).next (arcOf T U l r p hp x) =
      arcOf T U l r p hp ((refineTable T l).next x))
    (hout : ∀ c ∈ (refineTable T l).ends, (refineTable U r).out c =
      arcOf T U l r p hp ((refineTable T l).out c))
    (hshift : (refine T l).obj.shift = (refine U r).obj.shift)
    (hpair : ∀ c ∈ D.crossingList,
      s((refine U r).tail (E.pair (crossingOf q hq c)).1,
        (refine U r).tail (E.pair (crossingOf q hq c)).2) =
      s(arcOf T U l r p hp ((refine T l).tail (D.pair c).1),
        arcOf T U l r p hp ((refine T l).tail (D.pair c).2)))
    (hbase : ∀ c ∈ D.crossingList, E.base (crossingOf q hq c) = D.base c) :
    Reordering D E where
  left := refine T l
  right := refine U r
  arc := arcOf T U l r p hp
  smoothing := (relabel_eq_iff _).mpr
    ⟨fun x => by
      rw [(refineTable U r).next_eq, (refineTable T l).next_eq]
      exact hnext x ((refineTable T l).mem_arcs x),
    fun c => by
      rw [(refineTable U r).out_eq, (refineTable T l).out_eq]
      exact hout c ((refineTable T l).mem_ends c), hshift⟩
  crossing := crossingOf q hq
  pair c := hpair c (D.mem_crossingList c)
  base c := hbase c (D.mem_crossingList c)

end Diagram.Reordering
end ExoticS4.Gl2.Tangle
