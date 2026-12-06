module

public import ExoticS4.Spikes.AlternatingR3CutWebs
public import ExoticS4.Spikes.AlternatingR3Bigon
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedNormalization

/-!
# The five primitive disks in a common exterior for ETW (3-6)

ETW lines 1571–1584, 1622–1626. In shaded orientation every active sheet
has one incoming and one outgoing collar on its disk. The incoming and
outgoing primitive port dictionaries are independent. The spectator
crossings keep the same physical names on both sides. Three pairs of additional
straight arcs retain the three exterior cuts of the entire picture.
-/

@[expose] public section
namespace ExoticS4.Spikes.AlternatingCuts.Boxes

open Gl2.Tangle

/-- Use the expanded side of the bigon, or the 121 side of the grouped move. -/
def expanded (e : Fin 5) : Fin 6 := if e.val < 2 then e.succ else e.castSucc

/-- All sheets meeting the primitive disk in physical A, B, C order. -/
def sheets (e : Fin 5) : List (Fin 3) :=
  (List.finRange 3).filter fun s => (word (expanded e) s).any (active e).contains

/-- Spectator crossing leaves in the chosen exterior tensor order. -/
def spectators (e : Fin 5) : List Nat :=
  (List.range 7).filter fun n =>
    (0 :: fingerLabels (expanded e)).contains n && !(active e).contains n

/-- The crossing names in the local tensor order. A contracted bigon has no crossing leaves. -/
def localOrder (e : Fin 5) (side : Bool) : List Nat :=
  if e = 2 then
    if side then (active e).reverse else active e
  else if (decide (e.val < 2)) == side then active e else []

/-- At every shared still the factor orders are the orders used in the physical
cube's signed saddle comparison of ETW (3-6), lines 1571–1584. -/
theorem factor_orders (i : Fin 4) :
    localOrder i.castSucc true ++ spectators i.castSucc = outgoing i ∧
    localOrder i.succ false ++ spectators i.succ = incoming i := by
  fin_cases i <;> decide

/-- Positions of the input and output collars of the hole in its actual primitive. -/
def portLists (e : Fin 5) : List Nat × List Nat :=
  if e = 2 then ([1,2,0], [0,2,1])
  else if e = 1 || e = 4 then ([1,0], [0,1])
  else ([0,1], [1,0])

/-- Port number of a physical tab. The output tab of a spectator is numbered
by its side along the physical sheet; the oriented smoothing pairs it with
the opposite side on the other sheet. The hole receives its two dictionaries. -/
def slot (e : Fin 5) (s : Fin 3) (n : Nat) (after output : Bool) : Nat :=
  if n = 7 then
    (if output then (portLists e).2 else (portLists e).1)[(sheets e).idxOf s]?.getD 0
  else if n = 8 then
    (sheets e).length + 2 * (spectators e).length + (if output then 0 else 3) + s.val
  else (sheets e).length + 2 * (spectators e).idxOf n + (if output then after else !after).toNat

/-- The prefixes along a physical sheet, with the hole marked by 7. Each
token carries the number of crossings passed on reaching its first tab. -/
def tokens (e : Fin 5) (s : Fin 3) : List (Nat × Nat) :=
  let w := word (expanded e) s
  let pre := (exteriorWords e s).1
  let post := (exteriorWords e s).2
  pre.zipIdx ++ (if (sheets e).contains s then [(7, pre.length)] else []) ++
    post.zipIdx (w.length - post.length)

/-- All connections from a shaded output to the next shaded input along
one physical sheet. The cut terminal 8 carries its original boundary label. -/
def sheetWiring (e : Fin 5) (s : Fin 3) : List (Nat × Nat) :=
  let t := tokens e s
  let ends := t ++ [(8,(word (expanded e) s).length)]
  ((8 :: t.map Prod.fst).zip ends).map fun (a,b,p) =>
    if p % 2 = 0 then (slot e s a true true, slot e s b false false)
    else (slot e s b false true, slot e s a true false)

/-- Exterior connections on all physical sheets, read in checkerboard direction. -/
def wiring (e : Fin 5) : List (Nat × Nat) :=
  (List.finRange 3).flatMap (sheetWiring e) ++ (List.finRange 3).map fun s =>
    (slot e s 8 false false, slot e s 8 true true)

/-- The wiring as a permutation table in hole, spectator and boundary port order. -/
def table : Fin 5 → List Nat
  | 0 => [13,5,6,1,2,11,4,12,3,0,7,8,9,10]
  | 1 => [3,8,6,11,2,15,4,16,10,17,0,5,1,9,7,12,13,14]
  | 2 => [9,5,4,1,14,3,15,0,16,7,2,10,8,6,11,12,13]
  | 3 => [8,15,10,0,1,16,2,17,4,3,6,9,11,7,5,12,13,14]
  | 4 => [12,3,6,11,2,13,4,1,7,5,0,8,9,10]

/-- Every table connection is a traced physical segment of the exterior,
and the output and input lists each exhaust the port set exactly once. -/
theorem wiring_table (e : Fin 5) :
    (wiring e).Perm ((List.range (table e).length).zip (table e)) ∧
      (table e).Perm (List.range (table e).length) := by
  fin_cases e <;> decide

/-- The packed table width from the actual number of spectators. -/
def width (e : Fin 5) := (if e = 2 then 3 else 2) + (2 * (spectators e).length + 6)

/-- The computed gluing permutation, with inverse from the position in the table. -/
def tablePerm (e : Fin 5) : Equiv.Perm (Fin (width e)) where
  toFun i := ⟨((table e)[i.val]?.getD 0) % width e,
    Nat.mod_lt _ (by fin_cases e <;> decide)⟩
  invFun j := ⟨(table e).idxOf j.val % width e, Nat.mod_lt _ (by fin_cases e <;> decide)⟩
  left_inv := by fin_cases e <;> decide
  right_inv := by fin_cases e <;> decide

/-- The ordered spectator ports, ending with the three external cuts. -/
def Ports : List Nat → Type
  | [] => Fin 3 ⊕ Fin 3
  | _ :: rest => Bool ⊕ Ports rest

/-- The three terminal ports give the three physical boundary cuts of the full diagram. -/
def terminal : (l : List Nat) → Fin 3 ↪ Ports l
  | [] => Function.Embedding.inr
  | _ :: l => (terminal l).trans Function.Embedding.inr

/-- Pack the spectator tensor ports in their physical order. -/
def packing : (l : List Nat) → Ports l ≃ Fin (2 * l.length + 6)
  | [] => finSumFinEquiv
  | _ :: l => ((finTwoEquiv.symm.sumCongr (packing l)).trans finSumFinEquiv).trans
      (finCongr (by simp; omega))

/-- Boundary type of the named primitive. -/
abbrev Hole (e : Fin 5) := if e = 2 then Fin 3 else Bool

/-- The input and output label type occupies the first slots of the full tensor. -/
def holePacking (e : Fin 5) : Hole e ≃ Fin (if e = 2 then 3 else 2) := by
  unfold Hole
  split <;> first | exact Equiv.refl _ | exact finTwoEquiv.symm

open CategoryTheory FoamCat ReidemeisterDiagram MovieTool.R3Input

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

noncomputable section

/-- Signed spectator crossings, each straight on its oriented smoothing, and
two terminal arcs per sheet on opposite sides of its external marked cut. -/
def outside : (l : List Nat) → Diagram P k (Ports l)
  | [] => .flat (FoamCat.tensorObj ReidemeisterThree.strands ReidemeisterThree.strands)
  | n :: l => .tensor (if positive n then .positive swapArcs false true Bool.false_ne_true
      else .negative twoArcs false true Bool.false_ne_true) (outside l)

/-- The concrete one-hole exterior of each event in ETW (3-6). The same
context embeds both directions of the named map and both its endpoint diagrams. -/
def context (e : Fin 5) : DiagramContext P k (Hole e) (Fin 3) :=
  let ports := ((holePacking e).sumCongr (packing (spectators e))).trans finSumFinEquiv
  .close ((terminal (spectators e)).trans Function.Embedding.inr)
    (.reglue (ports.symm.permCongr (tablePerm e)) (.left .hole (outside (spectators e))))

/-- The five primitive endpoint pairs in physical movie order. -/
def inside (e : Fin 5) (after : Bool) : Diagram P k (Hole e) := by
  revert e
  refine Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))))
  · exact if after then antiparallelBigon else r2Strands
  · exact if after then parallelBigon else r2Strands
  · exact if after then rightSigned true true false else leftSigned true true false
  · exact if after then r2Strands else parallelBigon
  · exact if after then r2Strands else antiparallelBigon

/-- The actual chosen primitive map in increasing movie time. The east
antiparallel projection uses the independently signed representative. -/
def forward (e : Fin 5) : (inside (P := P) (k := k) e false).complex ⟶
    (inside e true).complex := by
  revert e
  refine Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))))
  · exact (AlternatingR3.siteEquiv false).inv
  · exact parallelEquiv.inv
  · exact (ReidemeisterThree.mixedPrimitive true true).hom
  · exact parallelEquiv.hom
  · exact (AlternatingR3.siteEquiv true).hom

/-- The reverse physical clip uses the inverse of each signed representative. -/
def backward (e : Fin 5) : (inside (P := P) (k := k) e true).complex ⟶
    (inside e false).complex := by
  revert e
  refine Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))))
  · exact (AlternatingR3.siteEquiv false).hom
  · exact parallelEquiv.hom
  · exact (ReidemeisterThree.mixedPrimitive true true).inv
  · exact parallelEquiv.inv
  · exact (AlternatingR3.siteEquiv true).inv

/-- A full factored endpoint with its spectator crossing complexes attached. -/
def endpoint (e : Fin 5) (after : Bool) : Diagram P k (Fin 3) :=
  (context e).plug (inside e after)

/-- The five actual placed forward chain maps, each in its traced exterior. -/
def placedForward (e : Fin 5) : (endpoint (P := P) (k := k) e false).complex ⟶
    (endpoint e true).complex := (context e).map (forward e)

/-- The five actual placed backward chain maps, each in the very same exterior. -/
def placedBackward (e : Fin 5) : (endpoint (P := P) (k := k) e true).complex ⟶
    (endpoint e false).complex := (context e).map (backward e)

end
end ExoticS4.Spikes.AlternatingCuts.Boxes
