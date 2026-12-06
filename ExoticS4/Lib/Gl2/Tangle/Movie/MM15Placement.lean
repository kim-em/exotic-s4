/- The placed MM15 saddle bundles (Bar-Natan l.956–978, 1940–1945; F l.1346–1354). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Morse

/-!
# The rectangular presentations of the MM15 saddle bundles

The boundary labels of the three-strand rectangle are top 2, bottom 1, bottom 3
on the outgoing side and bottom 2, top 1, top 3 on the incoming side. In the
saddle movie a travelling wire passes the two strands of the front disk. The
two crossings are at the first and second sites in that order. The front saddle
acts at the second site before the braid and the first site after it.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM15
open CategoryTheory Equiv

/-- Stacking keeps the outgoing top cut of the upper rectangle and the two
outgoing bottom cuts of the lower rectangle. -/
def stripBoundary : Fin 3 ↪ Fin 3 ⊕ Fin 3 :=
  ⟨fun c => if c = 0 then .inl c else .inr c, by decide⟩

/-- Checkerboard stacking on flat states, with the internal three cuts glued. -/
def stackWeb {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F) :
    Web (Fin 3) (E ⊕ F) :=
  ((W.tensor V).reglue (sumComm (Fin 3) (Fin 3))).reindex stripBoundary

/-- The straight resolution and the two possible cup-cap resolutions in the
outgoing labels of the T2 strip. -/
def stripWeb (site : Bool) (turned : Bool) : Web (Fin 3) (Fin 3) :=
  ⟨if turned then swap 0 (if site then 2 else 1) * 1 else 1,
    Function.Embedding.refl _⟩

/-- Arc labels of the strip with a flat disk and both crossings. -/
abbrev StripArcs := (Fin 3 ⊕ Fin 3) ⊕ Fin 3

/-- The turnback and through resolutions in the three-layer strip.
`frontTurned` is false at the source of the saddle, and true at its target. -/
def placedWeb (after frontTurned i j : Bool) : Web (Fin 3) StripArcs :=
  if after then stackWeb (stackWeb (stripWeb false i) (stripWeb true j))
    (stripWeb false frontTurned)
  else stackWeb (stackWeb (stripWeb true frontTurned) (stripWeb false i)) (stripWeb true j)

/-- The successor in a stacked strip, written without the gluing operation.
This table is used to check the components of the placed resolutions. -/
def stripNext (U M L : Web (Fin 3) (Fin 3)) : StripArcs → StripArcs
  | .inl (.inl c) =>
    if c = 0 then .inr (L.next c) else .inl (.inr (M.next c))
  | .inl (.inr c) =>
    if c = 0 then .inl (.inl (U.next c)) else .inr (L.next c)
  | .inr c =>
    if c = 0 then .inl (.inr (M.next c)) else .inl (.inl (U.next c))

private theorem stackWeb_next_upper {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F)
    (c : Fin 3) : (stackWeb W V).next (.inl (W.out c)) = .inr (V.next (V.out c)) :=
  Web.reglue_next_out (W.tensor V) (sumComm (Fin 3) (Fin 3)) (.inl c)

private theorem stackWeb_next_lower {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F)
    (c : Fin 3) : (stackWeb W V).next (.inr (V.out c)) = .inl (W.next (W.out c)) :=
  Web.reglue_next_out (W.tensor V) (sumComm (Fin 3) (Fin 3)) (.inr c)

private theorem stackWeb_next_internal {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F)
    (p : E) (h : p ∉ Set.range W.out) :
    (stackWeb W V).next (.inl p) = .inl (W.next p) :=
  Web.reglue_next_of_notMem (W.tensor V) (sumComm (Fin 3) (Fin 3))
    (by simpa [Web.tensor, Set.mem_range] using h)

/-- Outgoing ends of the three-layer strip. -/
def stripOut (c : Fin 3) : StripArcs := if c = 0 then .inl (.inl c) else .inr c

@[simp] theorem stripWeb_out (s t : Bool) (c : Fin 3) : (stripWeb s t).out c = c :=
  by cases t <;> rfl

/-- The actual gluing has the indicated outgoing ends. -/
theorem placedWeb_out (after frontTurned i j : Bool) (c : Fin 3) :
    (placedWeb after frontTurned i j).out c = stripOut c := by
  cases after <;> cases frontTurned <;> cases i <;> cases j <;> fin_cases c <;> rfl

private theorem stackStack_next (u m l : Bool × Bool) (p : StripArcs) :
    (stackWeb (stackWeb (stripWeb u.1 u.2) (stripWeb m.1 m.2)) (stripWeb l.1 l.2)).next p =
      stripNext (stripWeb u.1 u.2) (stripWeb m.1 m.2) (stripWeb l.1 l.2) p := by
  let U := stripWeb u.1 u.2
  let M := stripWeb m.1 m.2
  let L := stripWeb l.1 l.2
  rcases p with ((p | p) | p) <;> fin_cases p
  · exact stackWeb_next_upper (stackWeb U M) L 0
  · exact (stackWeb_next_internal (stackWeb U M) L (.inl 1) (by decide +revert)).trans
      (congrArg Sum.inl (stackWeb_next_upper U M 1))
  · exact (stackWeb_next_internal (stackWeb U M) L (.inl 2) (by decide +revert)).trans
      (congrArg Sum.inl (stackWeb_next_upper U M 2))
  · exact (stackWeb_next_internal (stackWeb U M) L (.inr 0) (by decide +revert)).trans
      (congrArg Sum.inl (stackWeb_next_lower U M 0))
  · exact stackWeb_next_upper (stackWeb U M) L 1
  · exact stackWeb_next_upper (stackWeb U M) L 2
  · exact (stackWeb_next_lower (stackWeb U M) L 0).trans
      (congrArg Sum.inl (stackWeb_next_upper U M 0))
  · exact (stackWeb_next_lower (stackWeb U M) L 1).trans
      (congrArg Sum.inl (stackWeb_next_lower U M 1))
  · exact (stackWeb_next_lower (stackWeb U M) L 2).trans
      (congrArg Sum.inl (stackWeb_next_lower U M 2))

/-- The explicit successor of the before or after placement. -/
def placedNext (after frontTurned i j : Bool) : StripArcs → StripArcs :=
  if after then stripNext (stripWeb false i) (stripWeb true j) (stripWeb false frontTurned)
  else stripNext (stripWeb true frontTurned) (stripWeb false i) (stripWeb true j)

/-- The successor table is that of the actual placed web. -/
theorem placedWeb_next (after frontTurned i j : Bool) (p : StripArcs) :
    (placedWeb after frontTurned i j).next p = placedNext after frontTurned i j p :=
  if h : after then by
    simpa only [placedWeb, placedNext, ite_eq_left h] using stackStack_next (false, i) (true, j)
      (false, frontTurned) p
  else by
    simpa only [placedWeb, placedNext, ite_eq_right h] using stackStack_next (true, frontTurned)
      (false, i) (true, j) p

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- The three through strands in stored shift zero. -/
abbrev strip : FoamCat P k (Fin 3) := ⟨Fin 3, stripWeb false false, 0⟩

/-- The changing arcs of a local crossing or saddle. -/
def siteArc (site : Bool) : Fin 3 := if site then 2 else 1

/-- The two arcs at the chosen site are distinct. -/
theorem site_ne (site : Bool) : (0 : Fin 3) ≠ siteArc site := by
  cases site <;> decide

/-- Crossing leaf with straight first smoothing, for either sign of the
crossing. The two placements interchange which crossing is negative. -/
def crossing (site negative : Bool) : Diagram P k (Fin 3) :=
  if negative then .negative strip 0 (siteArc site) (site_ne site)
  else .positive strip 0 (siteArc site) (site_ne site)

/-- Put the lower or upper half of the strip next to a hole, and glue them. -/
def stripContext (ext : Diagram P k (Fin 3)) (holeBelow : Bool) :
    DiagramContext P k (Fin 3) (Fin 3) :=
  .close stripBoundary (.reglue (sumComm (Fin 3) (Fin 3))
    (if holeBelow then .right ext .hole else .left .hole ext))

/-- The two crossing leaves of the common braid, in strip order. -/
def braid (negativeFirst : Bool) : Diagram P k (Fin 3) :=
  (stripContext (crossing true (!negativeFirst)) false).plug (crossing false negativeFirst)

/-- The front disk is above the braid on the before side and below it on the
after side. On the before side the tensor parentheses retain both crossing
leaves in the same order as on the after side. -/
def saddleContext (negativeFirst after : Bool) : DiagramContext P k (Fin 3) (Fin 3) :=
  if after then stripContext (braid negativeFirst) true
  else .close stripBoundary (.reglue (sumComm (Fin 3) (Fin 3))
    (.left (stripContext (crossing false negativeFirst) false)
      (crossing true (!negativeFirst))))

/-- The actual shifted turnback at the site of the front saddle. -/
def front (after : Bool) : FoamCat P k (Fin 3) :=
  (strip (P := P) (k := k)).surgery 0 (siteArc (!after))

/-- The two-crossing through cube with the flat front disk attached. -/
def throughDiagram (negativeFirst after : Bool) : Diagram P k (Fin 3) :=
  (saddleContext negativeFirst after).plug (.flat strip)

/-- The two-crossing turnback cube with the front saddle already applied. -/
def turnbackDiagram (negativeFirst after : Bool) : Diagram P k (Fin 3) :=
  (saddleContext negativeFirst after).plug (.flat (front after))

/-- The actual placed saddle is the tensor of the front foam with the two
crossing identities, followed by the indicated gluing. -/
def placedSaddle (negativeFirst after : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst after).complex ⟶
      (turnbackDiagram negativeFirst after).complex :=
  (saddleContext negativeFirst after).map (strip.saddleMap (site_ne (!after)))

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Both saddle bundles retain the two crossings. -/
theorem placed_crossings (negativeFirst after : Bool) :
    ((throughDiagram (P := P) (k := k) negativeFirst after).crossings,
      (turnbackDiagram (P := P) (k := k) negativeFirst after).crossings) = (2, 2) := by
  cases after <;> cases negativeFirst <;> rfl


/-- The vertex `ij` at either end of either placed saddle. -/
def stripVertex (negativeFirst after turned i j : Bool) :
    ((saddleContext (P := P) (k := k) negativeFirst after).plug
      (.flat (if turned then front after else strip))).complex.X.ι := by
  cases negativeFirst <;> cases after <;> first | exact ((i, j), ()) | exact (((), i), j)

/-- Stored shift of the two-crossing vertex, before adding the front saddle's shift. -/
def stripDegree (i j : Bool) : ℤ := (if i then 0 else -1) + (if j then 1 else 0)

/-- The placed web table reads the vertices of the actual diagram cube, with
one extra stored quantum shift when the front saddle has been applied. -/
theorem placed_vertex (negativeFirst after turned i j : Bool) :
    ((saddleContext (P := P) (k := k) negativeFirst after).plug
      (.flat (if turned then front after else strip))).complex.X.X
        (stripVertex negativeFirst after turned i j) =
      ⟨StripArcs, placedWeb after turned i j, stripDegree i j + (if turned then 1 else 0)⟩ := by
  cases negativeFirst <;> cases after <;> cases turned <;> cases i <;> cases j <;> rfl

/-- The changing crossing order does not change the total homological degree. -/
theorem placed_degree (negativeFirst after turned i j : Bool) :
    ((saddleContext (P := P) (k := k) negativeFirst after).plug
      (.flat (if turned then front after else strip))).complex.deg
        (stripVertex negativeFirst after turned i j) = stripDegree i j := by
  cases negativeFirst <;> cases after <;> cases turned <;> cases i <;> cases j <;> rfl


/-- Embed the changing arcs of either crossing in the three-layer strip. -/
def crossingArcs (after second : Bool) (a : Fin 3) : StripArcs :=
  match after, second with
  | false, false => .inl (.inr a)
  | false, true => .inr a
  | true, false => .inl (.inl a)
  | true, true => .inl (.inr a)

/-- Embed the two arc labels of the front disk in the strip. -/
def frontArcs (after : Bool) (a : Fin 3) : StripArcs :=
  if after then .inr a else .inl (.inl a)

/-- Changing the first crossing acts on its two strip arcs. -/
theorem placedWeb_first_surgery (after turned j : Bool) :
    (placedWeb after turned false j).surgery (crossingArcs after false 0)
      (crossingArcs after false 1) = placedWeb after turned true j := by
  refine Web.ext (Equiv.ext fun p => ?_) (Function.Embedding.ext fun c =>
    (placedWeb_out after turned false j c).trans (placedWeb_out after turned true j c).symm)
  simp only [Web.surgery_next, placedWeb_next]
  decide +revert

/-- Changing the second crossing acts on its two strip arcs. -/
theorem placedWeb_second_surgery (after turned i : Bool) :
    (placedWeb after turned i false).surgery (crossingArcs after true 0)
      (crossingArcs after true 2) = placedWeb after turned i true := by
  refine Web.ext (Equiv.ext fun p => ?_) (Function.Embedding.ext fun c =>
    (placedWeb_out after turned i false c).trans (placedWeb_out after turned i true c).symm)
  simp only [Web.surgery_next, placedWeb_next]
  decide +revert

/-- The front saddle performs the indicated surgery at every vertex. -/
theorem placedWeb_front_surgery (after i j : Bool) :
    (placedWeb after false i j).surgery (frontArcs after 0)
      (frontArcs after (siteArc (!after))) = placedWeb after true i j := by
  refine Web.ext (Equiv.ext fun p => ?_) (Function.Embedding.ext fun c =>
    (placedWeb_out after false i j c).trans (placedWeb_out after true i j c).symm)
  simp only [Web.surgery_next, placedWeb_next]
  decide +revert

end ExoticS4.Gl2.Tangle.MovieMove.MM15
