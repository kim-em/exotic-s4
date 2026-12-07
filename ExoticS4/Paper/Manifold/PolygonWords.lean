module

public import ExoticS4.Paper.Manifold.SeamData
public import ExoticS4.Topology.Pi1.FreeBasis

/-!
# Directed polygon circuits and meridian words

X l.658–669 specifies directed circuits through the exposed strips of Table 2.
A self strip and either midpoint change have trivial word after the vertex groups
are killed. An external strip gives the bar's stable letter, with the sign determined
by its direction (X l.844–855).
-/

@[expose] public section

set_option autoImplicit false

namespace ExoticS4.KnotBar

/-- A transition in (2.3). Strips use the indexing of `barMatch`, restricted to
the eleven exposed strips. The midpoint indices `0,1` refer to sections `8,9`. -/
inductive PolygonPassage
  /-- A Table 2 strip traversed from its first end when `forward` is true. -/
  | strip (m : Fin 11) (forward : Bool)
  /-- A change of basis at one of the two midpoint sections. -/
  | midpoint (i : Fin 2)
  deriving DecidableEq

/-- The transitions in (2.3) in actual path order. A forward strip traverses
the `firstSeam` and `secondSeam` markings of Table 2 in that order. -/
def polygonPassages : Fin 4 → List PolygonPassage :=
  ![[.strip 0 true, .strip 9 true, .strip 7 false, .strip 2 true],
    [.strip 1 true, .midpoint 1, .strip 5 false, .midpoint 0],
    [.strip 3 true, .strip 10 false, .strip 6 false],
    [.strip 4 true, .strip 8 false]]

/-- The initial and final legs of an oriented strip, or of a change at section 8
or 9. Leg labels are the slopes of Table 1. -/
def PolygonPassage.ends : PolygonPassage → (Fin 8 × Fin 12) × (Fin 8 × Fin 12)
  | .strip m forward =>
    let d := barMatch m.castSucc
    let a := (d.firstSeam, seamLeg d.firstSeam d.firstLeg)
    let b := (d.secondSeam, seamLeg d.secondSeam d.secondLeg)
    if forward then (a, b) else (b, a)
  | .midpoint i => if i = 0 then ((1, 8), (3, 8)) else ((3, 9), (2, 9))

/-- Whether the circuit changes section at an intermediate slope. -/
def PolygonPassage.isMidpoint : PolygonPassage → Bool
  | .strip _ _ => false
  | .midpoint _ => true

/-- The change between consecutive transitions. Ordinary interfaces exchange
the two seam labels. Midpoint changes already include the change of seam. -/
def PolygonPassage.follows (a b : PolygonPassage) : Prop :=
  if a.isMidpoint || b.isMidpoint then a.ends.2 = b.ends.1
  else a.ends.2.1.val = b.ends.1.2.val ∧ a.ends.2.2.val = b.ends.1.1.val

instance (a b : PolygonPassage) : Decidable (a.follows b) := by
  unfold PolygonPassage.follows
  infer_instance

/-- Polygon 0 crosses the slot 0–6 from the seam-0 self-match into the first
cable match, in the order and leg labels of X l.597–605, 665–669. -/
theorem polygonZero_cableMatch :
    let incoming := PolygonPassage.strip 0 true
    let cable := PolygonPassage.strip 9 true
    (polygonPassages 0).take 2 = [incoming, cable] ∧
      incoming.ends.2 = (0, 6) ∧ cable.ends = ((6, 0), (7, 5)) := by
  decide

/-- Polygon 2 crosses the other cable match in the reverse direction
(X l.597–605, 665–669). -/
theorem polygonTwo_cableMatch :
    let cable := PolygonPassage.strip 10 false
    cable ∈ polygonPassages 2 ∧ cable.ends = ((7, 1), (6, 4)) := by
  decide

/-- The directed transitions meet at the prescribed interfaces, including the
closing step of each circuit (X l.658–669). -/
theorem polygonPassages_close (j : Fin 4) :
    ((polygonPassages j).zip ((polygonPassages j).drop 1 ++ (polygonPassages j).take 1)).Forall
      (fun p ↦ p.1.follows p.2) := by
  revert j
  decide

/-- The index of an exposed strip; midpoint changes have no strip. -/
def PolygonPassage.stripIndex : PolygonPassage → Option (Fin 11)
  | .strip m _ => some m
  | .midpoint _ => none

/-- The circuits exhaust the eleven exposed strips exactly once. The exceptional
cable match contributes no strip (X l.621–623, 665–670). -/
theorem polygonPassages_strip_count (m : Fin 11) :
    (((List.ofFn polygonPassages).flatten).filterMap PolygonPassage.stripIndex).count m = 1 := by
  revert m
  decide

/-- The bar carrying an exposed strip of Table 2. -/
def stripBar (m : Fin 11) : Pi1.Bar :=
  ![Pi1.Bar.b03, Pi1.Bar.b12, Pi1.Bar.b45, Pi1.Bar.b67]
    (⟨m.val / 3, by omega⟩ : Fin 4)

/-- The graph word of an individual transition after the vertex groups die.
A forward external strip goes from the lower to the higher seam. -/
def PolygonPassage.word : PolygonPassage → FreeGroup Pi1.Bar
  | .midpoint _ => 1
  | .strip m forward =>
    let d := barMatch m.castSucc
    if d.firstSeam = d.secondSeam then 1
    else if forward then FreeGroup.of (stripBar m) else (FreeGroup.of (stripBar m))⁻¹

/-- The four directed circuits (2.3) give the four words of Theorem 2.2. -/
theorem polygonCircuit_word (j : Fin 4) :
    ((polygonPassages j).map PolygonPassage.word).prod = Pi1.meridianWord j := by
  fin_cases j <;>
    simp [polygonPassages, PolygonPassage.word, stripBar, barMatch, Pi1.meridianWord]

/-- Once the geometric paths for the individual passages have been compared with
the stable letters, their products form a free basis in the exterior group
(X l.844–855). -/
theorem polygon_freeBasis_of_passages {G : Type*} [Group G] (e : G ≃* FreeGroup Pi1.Bar)
    (read : PolygonPassage → G) (hread : ∀ p, e (read p) = p.word) :
    ∃ basis : FreeGroupBasis (Fin 4) G,
      ∀ j, basis j = ((polygonPassages j).map read).prod := by
  refine ⟨Pi1.meridianBasis.map e.symm, ?_⟩
  intro j
  apply e.injective
  rw [FreeGroupBasis.map_apply, MulEquiv.apply_symm_apply, Pi1.meridianBasis_apply]
  rw [← polygonCircuit_word, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left (fun p _ ↦ (hread p).symm)

end ExoticS4.KnotBar
