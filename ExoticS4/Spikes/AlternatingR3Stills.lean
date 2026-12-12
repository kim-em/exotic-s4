module

public import ExoticS4.Spikes.AlternatingR3Boxes
public import ExoticS4.Lib.Gl2.Tangle.DiagramTable

/-!
# The intermediate diagrams of ETW (3-6)

ETW lines 1571–1584, F lines 1281–1283. Consecutive placed maps meet in diagrams with the same
crossings in different orders. Their complexes are isomorphic, with the Koszul signs. Hence the
five maps compose to a homotopy equivalence.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Spikes.AlternatingCuts.Boxes

open Gl2.Tangle CategoryTheory FoamCat ReidemeisterDiagram MovieTool.R3Input

variable {R k : Type} [CommRing R] {P : Gl2.Pigments R}

/-- The data of a crossing on two arcs, straight or exchanged in its first smoothing. -/
def pairData (sign exchanged : Bool) : TableData :=
  ⟨if exchanged then [1, 0] else [0, 1], [0, 1], [0], [1], [if sign then -1 else 0],
    if sign then -1 else 0⟩

/-- The data of two exchanged arcs. -/
def strandsData : TableData := ⟨[1, 0], [0, 1], [], [], [], 0⟩

/-- The data of a bigon. -/
def bigonData (exchanged : Bool) : TableData :=
  (((pairData true exchanged).tensor (pairData false exchanged)).reglue [2, 0, 1, 3]).close [1, 3]

/-- The data of a braid crossing on three strands. -/
def braidData (front sign : Bool) : TableData :=
  ⟨if sign then (if front then [2, 1, 0] else [0, 2, 1]) else [0, 1, 2], [0, 1, 2],
    [if front then 0 else 1], [2], [if sign then -1 else 0], if sign then -1 else 0⟩

/-- The data of two stacked diagrams on three strands. -/
def stackData (d e : TableData) : TableData :=
  ((d.tensor e).reglue [3, 4, 5, 0, 1, 2]).close [0, 1, 5]

/-- The data inside an event disk. -/
def insideData (e : Fin 5) (after : Bool) : TableData :=
  if e = 2 then
    if after then stackData (stackData (braidData false false) (braidData true true))
      (braidData false true)
    else stackData (stackData (braidData true true) (braidData false true)) (braidData true false)
  else if decide (e.val < 2) = after then bigonData (e = 1 || e = 3) else strandsData

/-- The data of the spectator crossings. -/
def outsideData : List Nat → TableData
  | [] => TableData.tensor ⟨[0, 1, 2], [0, 1, 2], [], [], [], 0⟩
      ⟨[0, 1, 2], [0, 1, 2], [], [], [], 0⟩
  | n :: l => (pairData (positive n) (positive n)).tensor (outsideData l)

/-- The data of a full endpoint. -/
def endpointData (e : Fin 5) (after : Bool) : TableData :=
  (((insideData e after).tensor (outsideData (spectators e))).reglue (table e)).close
    [width e - 3, width e - 2, width e - 1]

theorem first_reorders : (endpointData 0 true).Reorders (endpointData 1 false) [2, 10] []
    [8, 9, 1, 11, 2, 3, 4, 5, 6, 7, 0, 13, 14, 15, 16, 17, 10, 12] [3, 4, 0, 1, 2] := by
  decide +kernel

theorem second_reorders : (endpointData 1 true).Reorders (endpointData 2 false) [4, 6, 12] []
    [0, 2, 16, 15, 1, 5, 7, 10, 11, 12, 13, 14, 3, 8, 17, 18, 19, 20, 21, 22, 4, 9, 6]
    [0, 6, 1, 3, 4, 5, 2] := by
  decide +kernel

theorem third_reorders : (endpointData 2 true).Reorders (endpointData 3 false) [] [4, 1, 8]
    [4, 10, 11, 20, 1, 5, 8, 21, 0, 2, 3, 6, 7, 22, 9, 12, 13, 14, 15, 16, 17, 18, 19]
    [5, 2, 0, 1, 3, 4, 6] := by
  decide +kernel

theorem fourth_reorders : (endpointData 3 true).Reorders (endpointData 4 false) [] [5, 0]
    [0, 5, 4, 16, 17, 1, 6, 7, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15] [2, 0, 3, 1, 4] := by
  decide +kernel

/-- The numbers of a positive crossing with exchanged arcs. -/
def positiveSwap : (Diagram.positive (swapArcs (P := P) (k := k)) false true
    Bool.false_ne_true).Table (pairData true true) :=
  Diagram.Table.positive (X := swapArcs) (a := false) (b := true) Bool.false_ne_true
    (next := [1, 0]) (out := [0, 1]) .bool .bool (by rintro (_ | _) <;> rfl)
    (by rintro (_ | _) <;> rfl)

/-- The numbers of a positive crossing with straight arcs. -/
def positiveTwo : (Diagram.positive (twoArcs (P := P) (k := k)) false true
    Bool.false_ne_true).Table (pairData true false) :=
  Diagram.Table.positive (X := twoArcs) (a := false) (b := true) Bool.false_ne_true
    (next := [0, 1]) (out := [0, 1]) .bool .bool (by rintro (_ | _) <;> rfl)
    (by rintro (_ | _) <;> rfl)

/-- The numbers of a negative crossing with exchanged arcs. -/
def negativeSwap : (Diagram.negative (swapArcs (P := P) (k := k)) false true
    Bool.false_ne_true).Table (pairData false true) :=
  Diagram.Table.negative (X := swapArcs) (a := false) (b := true) Bool.false_ne_true
    (next := [1, 0]) (out := [0, 1]) .bool .bool (by rintro (_ | _) <;> rfl)
    (by rintro (_ | _) <;> rfl)

/-- The numbers of a negative crossing with straight arcs. -/
def negativeTwo : (Diagram.negative (twoArcs (P := P) (k := k)) false true
    Bool.false_ne_true).Table (pairData false false) :=
  Diagram.Table.negative (X := twoArcs) (a := false) (b := true) Bool.false_ne_true
    (next := [0, 1]) (out := [0, 1]) .bool .bool (by rintro (_ | _) <;> rfl)
    (by rintro (_ | _) <;> rfl)

/-- The numbers of two exchanged arcs. -/
def strandsTable : (r2Strands (P := P) (k := k)).Table strandsData :=
  Diagram.Table.flat (X := swapArcs) (next := [1, 0]) (out := [0, 1]) .bool .bool
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

/-- The numbers of a bigon. -/
def bigonTable {D E : Diagram P k Bool} {exchanged : Bool} (T : D.Table (pairData true exchanged))
    (U : E.Table (pairData false exchanged)) (hT : T.port.code = Bool.toNat)
    (hU : U.port.code = Bool.toNat) :
    (Diagram.compose bigonPerm bigonEmb D E).Table (bigonData exchanged) :=
  ((T.tensor U).reglue bigonPerm [2, 0, 1, 3] (by
    change ∀ c, Sum.elim T.port.code (fun y => 2 + U.port.code y) (bigonPerm c) =
      [2, 0, 1, 3].getD (Sum.elim T.port.code (fun y => 2 + U.port.code y) c) 0
    rw [hT, hU]
    decide)).close bigonEmb [1, 3] .bool (by
    change ∀ c, Sum.elim T.port.code (fun y => 2 + U.port.code y) (bigonEmb c) =
      [1, 3].getD c.toNat 0
    rw [hT, hU]
    decide)

/-- The numbers of the first braid crossing. -/
def firstTable (sign : Bool) :
    (ReidemeisterThree.first (P := P) (k := k) sign).Table (braidData true sign) :=
  match sign with
  | true => Diagram.Table.positive (X := ReidemeisterThree.firstTurnback) (a := (0 : Fin 3))
      (b := (2 : Fin 3)) (show (0 : Fin 3) ≠ 2 from by decide)
      (next := [2, 1, 0]) (out := [0, 1, 2]) (.fin 3) (.fin 3)
      (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl)
  | false => Diagram.Table.negative (X := ReidemeisterThree.strands) (a := (0 : Fin 3))
      (b := (2 : Fin 3)) (show (0 : Fin 3) ≠ 2 from by decide)
      (next := [0, 1, 2]) (out := [0, 1, 2]) (.fin 3) (.fin 3)
      (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl)

/-- The numbers of the second braid crossing. -/
def secondTable (sign : Bool) :
    (ReidemeisterThree.second (P := P) (k := k) sign).Table (braidData false sign) :=
  match sign with
  | true => Diagram.Table.positive (X := ReidemeisterThree.secondTurnback) (a := (1 : Fin 3))
      (b := (2 : Fin 3)) (show (1 : Fin 3) ≠ 2 from by decide)
      (next := [0, 2, 1]) (out := [0, 1, 2]) (.fin 3) (.fin 3)
      (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl)
  | false => Diagram.Table.negative (X := ReidemeisterThree.strands) (a := (1 : Fin 3))
      (b := (2 : Fin 3)) (show (1 : Fin 3) ≠ 2 from by decide)
      (next := [0, 1, 2]) (out := [0, 1, 2]) (.fin 3) (.fin 3)
      (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl)

/-- The numbers of two stacked diagrams. -/
def stackTable {D E : Diagram P k (Fin 3)} {d e : TableData} (T : D.Table d) (U : E.Table e)
    (hd : d.out.length = 3) (hT : T.port.code = Fin.val) (hU : U.port.code = Fin.val) :
    (ReidemeisterThree.stack D E).Table (stackData d e) :=
  ((T.tensor U).reglue (Equiv.sumComm _ _) [3, 4, 5, 0, 1, 2] (by
    change ∀ c, Sum.elim T.port.code (fun y => d.out.length + U.port.code y)
      (Equiv.sumComm _ _ c) = [3, 4, 5, 0, 1, 2].getD
        (Sum.elim T.port.code (fun y => d.out.length + U.port.code y) c) 0
    rw [hT, hU, hd]
    decide)).close ReidemeisterThree.stackingBoundary [0, 1, 5] (.fin 3) (by
    change ∀ c, Sum.elim T.port.code (fun y => d.out.length + U.port.code y)
      (ReidemeisterThree.stackingBoundary c) = [0, 1, 5].getD c.val 0
    rw [hT, hU, hd]
    decide)

/-- The numbers of six straight arcs. -/
def terminalTable : (outside (P := P) (k := k) []).Table (outsideData []) :=
  Diagram.Table.flat (X := tensorObj ReidemeisterThree.strands ReidemeisterThree.strands)
    (next := [0, 1, 2, 3, 4, 5]) (out := [0, 1, 2, 3, 4, 5]) ((Numbering.fin 3).sum (.fin 3))
    ((Numbering.fin 3).sum (.fin 3)) (by rintro (x | x) <;> fin_cases x <;> rfl)
    (by rintro (x | x) <;> fin_cases x <;> rfl)

/-- The numbers of one spectator crossing. -/
def spectatorTable (b : Bool) : (if b then
      (.positive swapArcs false true Bool.false_ne_true : Diagram P k Bool)
    else .negative twoArcs false true Bool.false_ne_true).Table (pairData b b) :=
  match b with
  | true => positiveSwap
  | false => negativeTwo

/-- The numbers of the spectator crossings. -/
def outsideTable : (l : List Nat) → (outside (P := P) (k := k) l).Table (outsideData l)
  | [] => terminalTable
  | n :: l => (spectatorTable (positive n)).tensor (outsideTable l)

theorem spectator_port (b c : Bool) :
    (spectatorTable (P := P) (k := k) b).port.code c = c.toNat := by
  cases b <;> rfl

/-- The ends of the spectators are numbered by the packing of the exterior. -/
theorem outside_port : (l : List Nat) → (c : Ports l) →
    (outsideTable (P := P) (k := k) l).port.code c = (packing l c).val
  | [], c => by rcases c with c | c <;> rfl
  | n :: l, .inl c => (spectator_port _ c).trans (by cases c <;> rfl)
  | n :: l, .inr c => by
    change 2 + (outsideTable (P := P) (k := k) l).port.code c = 2 + (packing l c).val
    rw [outside_port l c]

/-- The numbers inside an event disk. -/
def insideTable (e : Fin 5) (after : Bool) :
    (inside (P := P) (k := k) e after).Table (insideData e after) :=
  match e, after with
  | 0, false => strandsTable
  | 0, true => bigonTable positiveTwo negativeTwo rfl rfl
  | 1, false => strandsTable
  | 1, true => bigonTable positiveSwap negativeSwap rfl rfl
  | 2, false => stackTable (stackTable (firstTable true) (secondTable true) rfl rfl rfl)
      (firstTable false) rfl rfl rfl
  | 2, true => stackTable (stackTable (secondTable false) (firstTable true) rfl rfl rfl)
      (secondTable true) rfl rfl rfl
  | 3, false => bigonTable positiveSwap negativeSwap rfl rfl
  | 3, true => strandsTable
  | 4, false => bigonTable positiveTwo negativeTwo rfl rfl
  | 4, true => strandsTable

theorem inside_port (e : Fin 5) (after : Bool) (c : Hole e) :
    (insideTable (P := P) (k := k) e after).port.code c = (holePacking e c).val := by
  fin_cases e <;> cases after <;> rcases c with _ | _ <;> rfl

/-- The ports of an endpoint before gluing. -/
def ports (e : Fin 5) : Hole e ⊕ Ports (spectators e) ≃ Fin (width e) :=
  ((holePacking e).sumCongr (packing (spectators e))).trans finSumFinEquiv

theorem inside_out (e : Fin 5) (after : Bool) :
    (insideData e after).out.length = if e = 2 then 3 else 2 := by
  revert e after
  decide

theorem endpoint_port (e : Fin 5) (after : Bool) (c : Hole e ⊕ Ports (spectators e)) :
    ((insideTable (P := P) (k := k) e after).tensor (outsideTable (spectators e))).port.code c =
      (ports e c).val := by
  rcases c with c | c
  · exact inside_port e after c
  · change (insideData e after).out.length + (outsideTable (P := P) (k := k) _).port.code c = _
    rw [outside_port, inside_out]
    rfl

theorem table_perm (e : Fin 5) (i : Fin (width e)) :
    (tablePerm e i).val = (table e).getD i.val 0 := by
  revert e
  decide

theorem terminal_port (e : Fin 5) (c : Fin 3) :
    (ports e (.inr (terminal (spectators e) c))).val =
      [width e - 3, width e - 2, width e - 1].getD c.val 0 := by
  revert e c
  decide

/-- The numbers of a full endpoint. -/
def endpointTable (e : Fin 5) (after : Bool) :
    (endpoint (P := P) (k := k) e after).Table (endpointData e after) :=
  (((insideTable e after).tensor (outsideTable (spectators e))).reglue
    ((ports e).symm.permCongr (tablePerm e)) (table e) (fun c => by
      rw [endpoint_port, endpoint_port, ← table_perm]
      exact congrArg Fin.val ((ports e).apply_symm_apply _))).close
    ((terminal (spectators e)).trans Function.Embedding.inr)
    [width e - 3, width e - 2, width e - 1] (.fin 3)
    (fun c => (endpoint_port e after _).trans (terminal_port e c))

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The crossings at the first intermediate diagram. -/
def firstStill : (endpoint (P := P) (k := k) 0 true).Reordering (endpoint 1 false) :=
  (endpointTable 0 true).reordering (endpointTable 1 false) (fun _ => rfl) first_reorders

/-- The crossings at the second intermediate diagram. -/
def secondStill : (endpoint (P := P) (k := k) 1 true).Reordering (endpoint 2 false) :=
  (endpointTable 1 true).reordering (endpointTable 2 false) (fun _ => rfl) second_reorders

/-- The crossings at the third intermediate diagram. -/
def thirdStill : (endpoint (P := P) (k := k) 2 true).Reordering (endpoint 3 false) :=
  (endpointTable 2 true).reordering (endpointTable 3 false) (fun _ => rfl) third_reorders

/-- The crossings at the fourth intermediate diagram. -/
def fourthStill : (endpoint (P := P) (k := k) 3 true).Reordering (endpoint 4 false) :=
  (endpointTable 3 true).reordering (endpointTable 4 false) (fun _ => rfl) fourth_reorders

/-- The map inside each disk is a homotopy equivalence, with the reversed map as inverse. -/
def insideEquiv (e : Fin 5) : Cx.HEquiv (inside (P := P) (k := k) e false).complex
    (inside e true).complex where
  hom := forward e
  inv := backward e
  hom_inv := match e with
    | 0 => (AlternatingR3.siteEquiv false).inv_hom
    | 1 => parallelEquiv.inv_hom
    | 2 => (ReidemeisterThree.mixedPrimitive true true).hom_inv
    | 3 => parallelEquiv.hom_inv
    | 4 => (AlternatingR3.siteEquiv true).hom_inv
  inv_hom := match e with
    | 0 => (AlternatingR3.siteEquiv false).hom_inv
    | 1 => parallelEquiv.hom_inv
    | 2 => (ReidemeisterThree.mixedPrimitive true true).inv_hom
    | 3 => parallelEquiv.inv_hom
    | 4 => (AlternatingR3.siteEquiv true).inv_hom

/-- The placed maps are homotopy equivalences. -/
def placedEquiv (e : Fin 5) : Cx.HEquiv (endpoint (P := P) (k := k) e false).complex
    (endpoint e true).complex := (context e).mapHEquiv (insideEquiv e)

theorem placedEquiv_hom (e : Fin 5) :
    (placedEquiv (P := P) (k := k) e).hom = placedForward e := rfl

theorem placedEquiv_inv (e : Fin 5) :
    (placedEquiv (P := P) (k := k) e).inv = placedBackward e := rfl

/-- The alternating R3 move as the composite of the five placed maps of ETW (3-6)
(ETW l.1571–1584). -/
def alternatingEquiv : Cx.HEquiv (endpoint (P := P) (k := k) 0 false).complex
    (endpoint 4 true).complex :=
  (placedEquiv 0).trans <| (Cx.HEquiv.ofIso firstStill.iso).trans <|
    (placedEquiv 1).trans <| (Cx.HEquiv.ofIso secondStill.iso).trans <|
    (placedEquiv 2).trans <| (Cx.HEquiv.ofIso thirdStill.iso).trans <|
    (placedEquiv 3).trans <| (Cx.HEquiv.ofIso fourthStill.iso).trans (placedEquiv 4)

end ExoticS4.Spikes.AlternatingCuts.Boxes
