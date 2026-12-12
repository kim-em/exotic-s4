module

public import ExoticS4.Spikes.AlternatingR3Mirror
public import ExoticS4.Lib.Gl2.Tangle.MirrorTable
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM8

/-!
# The two sides of MM8

Bar-Natan Fig. 12, F lines 599–601, 1272–1283 and ETW Lemma 4.14 (lines 2039–2075). A strand
crosses the regular sheet twice, and both sides end at a negative curl beside the sheet. For
positive separation the curl is inserted first, passes the sheet by an R3 move, and the parallel
bigon is removed. For negative separation the antiparallel bigon is removed first.

The end `false` belongs to the strand with the curl, and `true` to the regular sheet.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Spikes.MM8

open Gl2.Tangle Equiv FoamCat ReidemeisterDiagram AlternatingCuts.Boxes

variable {R k : Type} [CommRing R] {P : Gl2.Pigments R}

/-- Four arcs, one after each incoming end and one before each outgoing end. -/
def terminal (n : ℤ) : Diagram P k (Fin 4) := .flat ⟨Fin 4, ⟨1, Function.Embedding.refl _⟩, n⟩

/-- A positive crossing. -/
def positiveCrossing : Diagram P k Bool := .positive swapArcs false true Bool.false_ne_true

/-- A negative crossing. -/
def negativeCrossing : Diagram P k Bool := .negative twoArcs false true Bool.false_ne_true

/-- The outgoing ends are the first two terminal arcs. -/
def ends : Bool ↪ Fin 4 := ⟨fun b => if b then 1 else 0, by decide⟩

/-- The data of the terminal arcs. -/
def terminalData (n : ℤ) : TableData := ⟨[0, 1, 2, 3], [0, 1, 2, 3], [], [], [], n⟩

/-- The numbers of the terminal arcs. -/
def terminalTable (n : ℤ) : (terminal (P := P) (k := k) n).Table (terminalData n) :=
  Diagram.Table.flat (X := ⟨Fin 4, ⟨1, Function.Embedding.refl _⟩, n⟩) (next := [0, 1, 2, 3])
    (out := [0, 1, 2, 3]) (.fin 4) (.fin 4)
    (fun x => by change Fin 4 at x; fin_cases x <;> rfl) (fun c => by fin_cases c <;> rfl)

/-- Glue a hole with the ends `A` and spectators with the ends `B` by a list of numbers. -/
def glue {A B : Type} {n m : ℕ} (a : Numbering A n) (b : Numbering B m) {p : List ℕ}
    (h : IsIndexing (n + m) (n + m) p) : Perm (A ⊕ B) := (a.sum b).equiv (a.sum b) h

/-- The ends of two crossings and the terminal arcs. -/
def twoPorts : Numbering (Bool ⊕ Bool ⊕ Fin 4) 8 := .sum .bool (.sum .bool (.fin 4))

/-- The ends of one crossing and the terminal arcs. -/
def onePort : Numbering (Bool ⊕ Fin 4) 6 := .sum .bool (.fin 4)

/-- The exterior of the curl inserted between the two crossings with the regular sheet. -/
def firstCurl : DiagramContext P k Unit Bool :=
  .close ((ends.trans (.trans .inr .inr)).trans .inr)
    (.reglue (glue Diagram.Table.unit twoPorts (p := [3, 0, 5, 1, 6, 7, 8, 4, 2]) (by decide))
      (.left .hole (positiveCrossing.tensor (negativeCrossing.tensor (terminal 0)))))

/-- The exterior of the parallel bigon, which contains the curl. -/
def parallelExterior : DiagramContext P k Bool Bool :=
  .close ((ends.trans .inr).trans .inr)
    (.reglue (glue .bool onePort (p := [5, 2, 0, 4, 6, 7, 3, 1]) (by decide))
      (.left .hole (negativeCrossing.tensor (terminal 0))))

/-- The exterior of the antiparallel bigon. The quantum shift is that of the curl. -/
def antiparallelExterior : DiagramContext P k Bool Bool :=
  .close (ends.trans .inr)
    (.reglue (glue .bool (.fin 4) (p := [2, 3, 4, 5, 1, 0]) (by decide))
      (.left .hole (terminal (-1))))

/-- The exterior of the curl inserted beside the regular sheet. -/
def lastCurl : DiagramContext P k Unit Bool :=
  .close (ends.trans .inr)
    (.reglue (glue Diagram.Table.unit (.fin 4) (p := [1, 3, 4, 0, 2]) (by decide))
      (.left .hole (terminal 0)))

/-- The exterior of the triangle: the strand with the curl passes it twice. -/
def triangleExterior : DiagramContext P k (Fin 3) Bool :=
  .close ⟨fun b => if b then 1 else 0, by decide⟩ (.reglue (swap 0 2) .hole)

/-- The data of a diagram in an exterior. -/
def placedData (d e : TableData) (p q : List ℕ) : TableData := ((d.tensor e).reglue p).close q

/-- The data of a negative curl. -/
def curlData : TableData := (pairData false false).close [0]

/-- The data of the strand after removal of the curl. -/
def curlStrandData : TableData := ⟨[1, 0], [0], [], [], [], -1⟩

/-- The data of the exterior of the first curl. -/
def firstCurlData (d : TableData) : TableData :=
  placedData d ((pairData true true).tensor ((pairData false false).tensor (terminalData 0)))
    [3, 0, 5, 1, 6, 7, 8, 4, 2] [5, 6]

/-- The data of the exterior of the parallel bigon. -/
def parallelData (d : TableData) : TableData :=
  placedData d ((pairData false false).tensor (terminalData 0)) [5, 2, 0, 4, 6, 7, 3, 1] [4, 5]

/-- The data of the exterior of the antiparallel bigon. -/
def antiparallelData (d : TableData) : TableData :=
  placedData d (terminalData (-1)) [2, 3, 4, 5, 1, 0] [2, 3]

/-- The data of the exterior of the last curl. -/
def lastCurlData (d : TableData) : TableData :=
  placedData d (terminalData 0) [1, 3, 4, 0, 2] [1, 2]

/-- The data of the triangle in its exterior. -/
def triangleData (d : TableData) : TableData := (d.mirror.reglue [2, 1, 0]).close [0, 1]

theorem start_reorders : (antiparallelData (bigonData false)).Reorders
    (firstCurlData curlStrandData) [0, 0] [] [0, 3, 4, 5, 6, 7, 8, 9, 1, 2] [0, 1] := by
  decide +kernel

theorem curl_reorders : (firstCurlData curlData).Reorders (triangleData (endpointData 0 false))
    [1, 1, 1, 9] [] [2, 8, 4, 5, 6, 7, 11, 12, 10, 1, 13, 0, 3, 9] [0, 1, 2] := by decide +kernel

theorem triangle_reorders : (triangleData (endpointData 4 true)).Reorders
    (parallelData (bigonData true)) [] [2, 2, 1, 8]
    [1, 8, 4, 5, 3, 11, 0, 12, 2, 9, 13, 6, 7, 10] [2, 1, 0] := by decide +kernel

theorem end_reorders : (parallelData strandsData).Reorders (lastCurlData curlData)
    [] [1, 5] [5, 1, 6, 0, 2, 3, 4, 7] [0] := by decide +kernel

theorem strand_reorders : (antiparallelData strandsData).Reorders (lastCurlData curlStrandData)
    [4] [5] [0, 5, 2, 3, 1, 6, 4] [] := by decide +kernel

/-- The numbers of a diagram in an exterior. -/
def placedTable {A B : Type} {D : Diagram P k A} {O : Diagram P k B} {d e : TableData}
    (T : D.Table d) (U : O.Table e) {n m : ℕ} (a : Numbering A n) (b : Numbering B m)
    (hn : d.out.length = n) (hT : ∀ c, T.port.code c = a.code c)
    (hU : ∀ c, U.port.code c = b.code c) {p : List ℕ} (h : IsIndexing (n + m) (n + m) p)
    (f : Bool ↪ B) {x y : ℕ} (hf : ∀ c, n + b.code (f c) = [x, y].getD c.toNat 0) :
    (Diagram.close (f.trans .inr) (.reglue (glue a b h) (D.tensor O))).Table
      (placedData d e p [x, y]) :=
  have hport (c : A ⊕ B) : (T.tensor U).port.code c = (a.sum b).code c := by
    rcases c with c | c
    · exact hT c
    · exact congrArg₂ (· + ·) hn (hU c)
  ((T.tensor U).reglue (glue a b h) p (fun c => by
    rw [hport, hport]
    exact (a.sum b).code_equiv (a.sum b) h c)).close (f.trans .inr) [x, y] .bool
    fun c => (hport _).trans (hf c)

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The numbers of a negative curl. -/
def curlTable : (negativeCurl (P := P) (k := k)).Table curlData :=
  negativeTwo.close curlEmb [0] Diagram.Table.unit fun _ => rfl

/-- The numbers of the strand after removal of the curl. -/
def curlStrandTable : (negativeStrand (P := P) (k := k)).Table curlStrandData :=
  Diagram.Table.flat (X := curlStrand.shiftBy (-1)) (next := [1, 0]) (out := [0]) .bool
    Diagram.Table.unit (by rintro (_ | _) <;> rfl) fun _ => rfl

/-- The numbers of a diagram in the exterior of the first curl. -/
def firstCurlTable {D : Diagram P k Unit} {d : TableData} (T : D.Table d)
    (hd : d.out.length = 1) (hT : ∀ c, T.port.code c = 0) :
    (firstCurl.plug D).Table (firstCurlData d) :=
  placedTable T (positiveSwap.tensor (negativeTwo.tensor (terminalTable 0))) Diagram.Table.unit
    twoPorts hd hT (by rintro (_ | _ | _) <;> rfl) _ (ends.trans (.trans .inr .inr)) (by decide)

/-- The numbers of a diagram in the exterior of the parallel bigon. -/
def parallelTable {D : Diagram P k Bool} {d : TableData} (T : D.Table d)
    (hd : d.out.length = 2) (hT : ∀ c, T.port.code c = c.toNat) :
    (parallelExterior.plug D).Table (parallelData d) :=
  placedTable T (negativeTwo.tensor (terminalTable 0)) .bool onePort hd hT
    (by rintro (_ | _) <;> rfl) _ (ends.trans .inr) (by decide)

/-- The numbers of a diagram in the exterior of the antiparallel bigon. -/
def antiparallelTable {D : Diagram P k Bool} {d : TableData} (T : D.Table d)
    (hd : d.out.length = 2) (hT : ∀ c, T.port.code c = c.toNat) :
    (antiparallelExterior.plug D).Table (antiparallelData d) :=
  placedTable T (terminalTable (-1)) .bool (.fin 4) hd hT (fun _ => rfl) _ ends (by decide)

/-- The numbers of a diagram in the exterior of the last curl. -/
def lastCurlTable {D : Diagram P k Unit} {d : TableData} (T : D.Table d)
    (hd : d.out.length = 1) (hT : ∀ c, T.port.code c = 0) :
    (lastCurl.plug D).Table (lastCurlData d) :=
  placedTable T (terminalTable 0) Diagram.Table.unit (.fin 4) hd hT (fun _ => rfl) _ ends
    (by decide)

/-- The numbers of the triangle in its exterior. -/
def triangleTable (e : Fin 5) (after : Bool) :
    (triangleExterior.plug (endpoint (P := P) (k := k) e after).mirror).Table
      (triangleData (endpointData e after)) :=
  ((endpointTable e after).mirror.reglue (swap 0 2) [2, 1, 0] (by
    change ∀ c : Fin 3, (swap 0 2 c).val = [2, 1, 0].getD c.val 0
    decide)).close _ [0, 1] .bool (by
    change ∀ c : Bool, (if c then (1 : Fin 3) else 0).val = [0, 1].getD c.toNat 0
    decide)

/-- The common first diagram. -/
def startStill : (antiparallelExterior.plug (antiparallelBigon (P := P) (k := k))).Reordering
    (firstCurl.plug negativeStrand) :=
  (antiparallelTable (bigonTable positiveTwo negativeTwo rfl rfl) rfl fun _ => rfl).reordering
    (firstCurlTable curlStrandTable rfl fun _ => rfl) (fun _ => rfl) start_reorders

/-- The diagram before the R3 move. -/
def curlStill : (firstCurl.plug (negativeCurl (P := P) (k := k))).Reordering
    (triangleExterior.plug (endpoint 0 false).mirror) :=
  (firstCurlTable curlTable rfl fun _ => rfl).reordering (triangleTable 0 false) (fun _ => rfl)
    curl_reorders

/-- The diagram after the R3 move. -/
def triangleStill : (triangleExterior.plug (endpoint (P := P) (k := k) 4 true).mirror).Reordering
    (parallelExterior.plug parallelBigon) :=
  (triangleTable 4 true).reordering
    (parallelTable (bigonTable positiveSwap negativeSwap rfl rfl) rfl fun _ => rfl) (fun _ => rfl)
    triangle_reorders

/-- The common last diagram. -/
def endStill : (parallelExterior.plug (r2Strands (P := P) (k := k))).Reordering
    (lastCurl.plug negativeCurl) :=
  (parallelTable strandsTable rfl fun _ => rfl).reordering
    (lastCurlTable curlTable rfl fun _ => rfl) (fun _ => rfl) end_reorders

/-- The diagram without crossings. -/
def strandStill : (antiparallelExterior.plug (r2Strands (P := P) (k := k))).Reordering
    (lastCurl.plug negativeStrand) :=
  (antiparallelTable strandsTable rfl fun _ => rfl).reordering
    (lastCurlTable curlStrandTable rfl fun _ => rfl) (fun _ => rfl) strand_reorders

/-- Insertion of a negative curl. -/
def curlEquiv : Cx.HEquiv (negativeStrand (P := P) (k := k)).complex negativeCurl.complex :=
  (reidemeisterOneNeg (P := P) (k := k)).symm

/-- Removal of a parallel bigon. -/
def parallelRemoval : Cx.HEquiv (parallelBigon (P := P) (k := k)).complex r2Strands.complex :=
  RII.Parallel.equiv (P := P) (k := k)

/-- Removal of an antiparallel bigon. -/
def antiparallelRemoval :
    Cx.HEquiv (antiparallelBigon (P := P) (k := k)).complex r2Strands.complex :=
  antiparallelEquiv (P := P) (k := k)

/-- The side of positive separation: insert the curl, move it across the regular sheet, and
remove the parallel bigon. -/
def positiveSide : Cx.HEquiv
    (antiparallelExterior.plug (antiparallelBigon (P := P) (k := k))).complex
    (lastCurl.plug negativeCurl).complex :=
  (Cx.HEquiv.ofIso startStill.iso).trans <|
    (firstCurl.mapHEquiv curlEquiv).trans <|
    (Cx.HEquiv.ofIso curlStill.iso).trans <|
    (triangleExterior.mapHEquiv mirrorAlternatingEquiv).trans <|
    (Cx.HEquiv.ofIso triangleStill.iso).trans <|
    (parallelExterior.mapHEquiv parallelRemoval).trans
      (Cx.HEquiv.ofIso endStill.iso)

/-- The side of negative separation: remove the antiparallel bigon and insert the curl. -/
def negativeSide : Cx.HEquiv
    (antiparallelExterior.plug (antiparallelBigon (P := P) (k := k))).complex
    (lastCurl.plug negativeCurl).complex :=
  (antiparallelExterior.mapHEquiv antiparallelRemoval).trans <|
    (Cx.HEquiv.ofIso strandStill.iso).trans
      (lastCurl.mapHEquiv curlEquiv)

end ExoticS4.Spikes.MM8
