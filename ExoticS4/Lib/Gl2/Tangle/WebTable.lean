/- Finite tables of webs (F l.1194–1198). -/
module

public import ExoticS4.Lib.Gl2.Tangle.WebRefinement

/-!
# Tables of webs

A table lists the arcs and the ends of a web, with computable successors. Tables are compatible
with disjoint unions, gluing and subdivision, so equalities of explicit webs can be decided.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Web
open Equiv

/-- A computable description of a web. -/
structure Table {C E : Type} [DecidableEq E] (W : Web C E) where
  /-- The arcs. -/
  arcs : List E
  mem_arcs : ∀ x, x ∈ arcs
  nodup_arcs : arcs.Nodup
  /-- The outgoing ends. -/
  ends : List C
  mem_ends : ∀ c, c ∈ ends
  /-- The successor of an arc. -/
  next : E → E
  next_eq : ∀ x, W.next x = next x
  /-- The arc at an outgoing end. -/
  out : C → E
  out_eq : ∀ c, W.out c = out c

namespace Table

variable {C C' E E' : Type} [DecidableEq E] [DecidableEq E']

/-- The disjoint union. -/
def tensor {W : Web C E} {V : Web C' E'} (T : W.Table) (U : V.Table) : (W.tensor V).Table where
  arcs := T.arcs.map Sum.inl ++ U.arcs.map Sum.inr
  mem_arcs
    | .inl x => List.mem_append_left _ (List.mem_map_of_mem (T.mem_arcs x))
    | .inr x => List.mem_append_right _ (List.mem_map_of_mem (U.mem_arcs x))
  nodup_arcs := (T.nodup_arcs.map Sum.inl_injective).append (U.nodup_arcs.map Sum.inr_injective)
    (by simp [List.Disjoint])
  ends := T.ends.map Sum.inl ++ U.ends.map Sum.inr
  mem_ends
    | .inl x => List.mem_append_left _ (List.mem_map_of_mem (T.mem_ends x))
    | .inr x => List.mem_append_right _ (List.mem_map_of_mem (U.mem_ends x))
  next := Sum.map T.next U.next
  next_eq
    | .inl x => congrArg Sum.inl (T.next_eq x)
    | .inr x => congrArg Sum.inr (U.next_eq x)
  out := Sum.map T.out U.out
  out_eq
    | .inl c => congrArg Sum.inl (T.out_eq c)
    | .inr c => congrArg Sum.inr (U.out_eq c)

/-- Keep the listed ends. -/
def reindex {W : Web C E} (T : W.Table) (f : C' ↪ C) (l : List C') (hl : ∀ c, c ∈ l) :
    (W.reindex f).Table where
  arcs := T.arcs
  mem_arcs := T.mem_arcs
  nodup_arcs := T.nodup_arcs
  ends := l
  mem_ends := hl
  next := T.next
  next_eq := T.next_eq
  out c := T.out (f c)
  out_eq c := T.out_eq (f c)

/-- Change the pairing of the ends. -/
def reglue {W : Web C E} (T : W.Table) (θ : Perm C) : (W.reglue θ).Table where
  arcs := T.arcs
  mem_arcs := T.mem_arcs
  nodup_arcs := T.nodup_arcs
  ends := T.ends
  mem_ends := T.mem_ends
  next x := T.next (((T.ends.find? fun c => T.out c = x).map fun c => T.out (θ c)).getD x)
  next_eq x := by
    change W.next (θ.viaEmbedding W.out x) = _
    rw [T.next_eq]
    refine congrArg T.next ?_
    cases h : T.ends.find? fun c => T.out c = x with
    | some c =>
      have hc : T.out c = x := by simpa using List.find?_some h
      rw [← hc, ← T.out_eq, Perm.viaEmbedding_apply, T.out_eq]
      rfl
    | none =>
      refine Perm.viaEmbedding_apply_of_notMem θ W.out x ?_
      rintro ⟨c, rfl⟩
      have := List.find?_eq_none.mp h c (T.mem_ends c)
      simp [T.out_eq] at this
  out := T.out
  out_eq := T.out_eq

/-- Insert an arc. -/
def subdivide {W : Web C E} (T : W.Table) (a : E) : (W.subdivide a).Table where
  arcs := none :: T.arcs.map some
  mem_arcs
    | none => List.mem_cons_self
    | some x => List.mem_cons_of_mem _ (List.mem_map_of_mem (T.mem_arcs x))
  nodup_arcs := List.nodup_cons.mpr ⟨by simp, T.nodup_arcs.map (Option.some_injective _)⟩
  ends := T.ends
  mem_ends := T.mem_ends
  next x := x.elim (some a) fun x => if T.next x = a then none else some (T.next x)
  next_eq x := by
    cases x with
    | none => simp [Web.subdivide, surgery, addCircle]
    | some x =>
      change swap (some a) none (some (W.next x)) = _
      rw [T.next_eq]
      by_cases h : T.next x = a
      · simp [h]
      · simp [h, swap_apply_def]
  out c := some (T.out c)
  out_eq c := congrArg some (T.out_eq c)

end Table
end ExoticS4.Gl2.Tangle.Web
