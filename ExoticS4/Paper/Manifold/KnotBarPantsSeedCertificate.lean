module

public import ExoticS4.Paper.Manifold.KnotBarPantsCombinatorics
public import Mathlib.Data.Finset.Sort

/-! # Uniqueness of the faces in the seed triangulation (X 1489–1496) -/

@[expose] public section
set_option maxRecDepth 16384

namespace ExoticS4.KnotBar.Pants

/-- The triangles in `triangles` containing both endpoints of the edge. -/
def trianglesOn {V : Type*} [DecidableEq V] (endpoints : V × V)
    (triangles : Finset (Finset V)) : Finset (Finset V) :=
  triangles.filter fun t => endpoints.1 ∈ t ∧ endpoints.2 ∈ t

/-- A subset of triangles has two incidences at each edge (X 1489–1496). -/
def HasTwoIncidences {V E : Type*} [DecidableEq V] (edge : E → V × V)
    (triangles : Finset (Finset V)) : Prop :=
  ∀ e, (trianglesOn (edge e) triangles).card = 2

-- The bounds on the unknown subset are the required and still possible triangles.
private abbrev TriangleBounds (V : Type*) := Finset (Finset V) × Finset (Finset V)

private def eliminate {V : Type*} [DecidableEq V] (endpoints : V × V)
    (bounds : TriangleBounds V) : Option (TriangleBounds V) :=
  let required := trianglesOn endpoints bounds.1
  let possible := trianglesOn endpoints bounds.2
  let undecided := possible \ required
  if undecided = ∅ then none
  else if required.card = 2 then some (bounds.1, bounds.2 \ undecided)
  else if possible.card = 2 then some (bounds.1 ∪ undecided, bounds.2)
  else none

-- Every subset with two incidences stays between the two bounds.
private theorem eliminate_sound {V : Type*} [DecidableEq V] {endpoints : V × V}
    {triangles : Finset (Finset V)} {before after : TriangleBounds V}
    (hlower : before.1 ⊆ triangles) (hupper : triangles ⊆ before.2)
    (hcount : (trianglesOn endpoints triangles).card = 2)
    (hstep : eliminate endpoints before = some after) :
    after.1 ⊆ triangles ∧ triangles ⊆ after.2 := by
  simp only [eliminate] at hstep
  split_ifs at hstep with hnone hrequired hpossible
  all_goals obtain rfl := Option.some.inj hstep
  · have heq : trianglesOn endpoints before.1 = trianglesOn endpoints triangles :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hlower)
        (hcount.trans hrequired.symm).le
    refine ⟨hlower, fun t ht => Finset.mem_sdiff.mpr ⟨hupper ht, ?_⟩⟩
    grind [trianglesOn]
  · have heq : trianglesOn endpoints triangles = trianglesOn endpoints before.2 :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hupper)
        (hpossible.trans hcount.symm).le
    exact ⟨Finset.union_subset hlower
      (Finset.sdiff_subset.trans (heq ▸ Finset.filter_subset _ _)), hupper⟩

private theorem replay_sound {V E : Type*} [DecidableEq V] (edge : E → V × V)
    {triangles : Finset (Finset V)} (hcount : HasTwoIncidences edge triangles)
    (order : List E) {before after : TriangleBounds V}
    (hlower : before.1 ⊆ triangles) (hupper : triangles ⊆ before.2)
    (hrun : order.foldlM (fun bounds e => eliminate (edge e) bounds) before = some after) :
    after.1 ⊆ triangles ∧ triangles ⊆ after.2 := by
  induction order generalizing before with
  | nil => simpa [← Option.some.inj hrun] using And.intro hlower hupper
  | cons e order ih =>
    cases hstep : eliminate (edge e) before with
    | none => simp [hstep] at hrun
    | some next =>
      obtain ⟨hlower', hupper'⟩ := eliminate_sound hlower hupper (hcount e) hstep
      exact ih hlower' hupper' (by simpa [hstep] using hrun)

namespace Seed

/-- The seed edges oriented from the smaller endpoint to the larger. -/
def edgePairs : List (Fin 28 × Fin 28) := List.ofFn edge

/-- The neighbors of a vertex with larger label. -/
def successors (a : Fin 28) : List (Fin 28) :=
  (edgePairs.filter fun p => p.1 == a).map Prod.snd

private theorem edge_lt : ∀ e, (edge e).1 < (edge e).2 := by
  decide

private theorem lt_of_mem_edgePairs {a b : Fin 28} (h : (a, b) ∈ edgePairs) : a < b :=
  let ⟨e, he⟩ := List.mem_ofFn.mp h
  by simpa only [he] using edge_lt e

private theorem mem_edgePairs_iff {a b : Fin 28} (h : a < b) :
    (a, b) ∈ edgePairs ↔ Adjacent a b := by
  rw [edgePairs, List.mem_ofFn]
  exact ⟨fun ⟨e, he⟩ => ⟨e, by rw [he]⟩, fun ⟨e, he⟩ =>
    (Sym2.eq_iff.mp he).elim (fun hp => ⟨e, Prod.ext hp.1 hp.2⟩)
      (fun hp => (h.not_gt (by simpa only [hp.1, hp.2] using edge_lt e)).elim)⟩

private theorem mem_successors {a b : Fin 28} : b ∈ successors a ↔ (a, b) ∈ edgePairs := by
  simp only [successors, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨fun ⟨p, ⟨hp, ha⟩, hb⟩ => (show p = (a, b) from Prod.ext ha hb) ▸ hp,
    fun hp => ⟨(a, b), ⟨hp, rfl⟩, rfl⟩⟩

/-- All three-cliques of the seed graph (X 1489–1496).
Each starts with an increasing edge `a,b`, extends to `c` along `b,c`,
and is retained exactly when its closing side `a,c` is present. -/
def cliques : Finset (Finset (Fin 28)) :=
  (edgePairs.flatMap fun (a, b) =>
    ((successors b).filter fun c => c ∈ successors a).map fun c => {a, b, c}).toFinset

private theorem mem_cliques_iff_ordered {t : Finset (Fin 28)} :
    t ∈ cliques ↔ ∃ a b c : Fin 28, a < b ∧ b < c ∧
      Adjacent a b ∧ Adjacent b c ∧ Adjacent a c ∧ t = {a, b, c} := by
  simp only [cliques, List.mem_toFinset, List.mem_flatMap, Prod.exists, List.mem_map,
    List.mem_filter, decide_eq_true_eq, mem_successors]
  exact ⟨fun ⟨a, b, hab, c, ⟨hbc, hac⟩, ht⟩ =>
    let ab := lt_of_mem_edgePairs hab
    let bc := lt_of_mem_edgePairs hbc
    ⟨a, b, c, ab, bc, (mem_edgePairs_iff ab).mp hab, (mem_edgePairs_iff bc).mp hbc,
      (mem_edgePairs_iff (ab.trans bc)).mp hac, ht.symm⟩,
    fun ⟨a, b, c, ab, bc, hab, hbc, hac, ht⟩ =>
      ⟨a, b, (mem_edgePairs_iff ab).mpr hab, c,
        ⟨(mem_edgePairs_iff bc).mpr hbc, (mem_edgePairs_iff (ab.trans bc)).mpr hac⟩, ht.symm⟩⟩

private theorem adjacent_symm {a b : Fin 28} : Adjacent a b → Adjacent b a :=
  fun ⟨e, he⟩ => ⟨e, he.trans (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩))⟩

/-- A vertex set is enumerated precisely when it is a three-clique of the seed graph
(X 1489–1496). -/
theorem mem_cliques_iff {t : Finset (Fin 28)} :
    t ∈ cliques ↔ t.card = 3 ∧ (t : Set (Fin 28)).Pairwise Adjacent := by
  rw [mem_cliques_iff_ordered]
  constructor
  · rintro ⟨a, b, c, ab, bc, hab, hbc, hac, rfl⟩
    refine ⟨Finset.card_eq_three.mpr ⟨a, b, c, ab.ne, (ab.trans bc).ne, bc.ne, rfl⟩, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | contradiction | assumption | exact adjacent_symm (by assumption)
  · rintro ⟨ht, hadj⟩
    let v := t.orderEmbOfFin ht
    have hmem (i : Fin 3) : v i ∈ t := t.orderEmbOfFin_mem ht i
    refine ⟨v 0, v 1, v 2, v.strictMono (by decide), v.strictMono (by decide),
      hadj (hmem 0) (hmem 1) (v.injective.ne (by decide)),
      hadj (hmem 1) (hmem 2) (v.injective.ne (by decide)),
      hadj (hmem 0) (hmem 2) (v.injective.ne (by decide)), ?_⟩
    have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    simpa only [hu, Finset.image_insert, Finset.image_singleton] using
      (t.image_orderEmbOfFin_univ ht).symm

/-- The seed has 66 three-cliques (X 1489–1496). -/
theorem cliques_card : cliques.card = 66 := by
  decide

/-- The vertex sets of the 52 triangles in `face` (X 1489–1496). -/
def faces : Finset (Finset (Fin 28)) :=
  Finset.univ.image fun f => {face f 0, face f 1, face f 2}

set_option maxHeartbeats 1600000 in
-- Check the vertex sets of the listed faces against the seed edges.
/-- The listed seed faces are three-cliques and use every edge twice (X 1489–1496). -/
theorem faces_incidence : faces ⊆ cliques ∧ HasTwoIncidences edge faces := by
  unfold HasTwoIncidences
  decide

private def eliminationOrder : List (Fin 78) :=
  [0, 1, 5, 3, 6, 8, 4, 10, 11, 13, 9, 14, 16, 21, 19, 20, 23, 24, 26, 32, 28, 30, 33, 29,
   35, 38, 34, 39, 40, 45, 43, 44, 48, 49, 52, 57, 55, 56, 59, 60, 62, 67, 64, 65, 70, 71, 68, 72]

set_option maxHeartbeats 3200000 in
-- Kernel reduction checks all 48 elimination steps on the 66 cliques.
private theorem eliminationOrder_result :
    eliminationOrder.foldlM (fun bounds e => eliminate (edge e) bounds) (∅, cliques) =
      some (faces, faces) := by
  decide

/-- The double-incidence condition determines the seed faces among all three-cliques
(X 1489–1496). -/
theorem eq_faces_of_twoIncidences {triangles : Finset (Finset (Fin 28))}
    (hcliques : triangles ⊆ cliques) (hcount : HasTwoIncidences edge triangles) :
    triangles = faces :=
  let h := replay_sound edge hcount eliminationOrder (Finset.empty_subset _) hcliques
    eliminationOrder_result
  Finset.Subset.antisymm h.2 h.1

end Seed

end ExoticS4.KnotBar.Pants
