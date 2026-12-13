module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSewingOrientation

/-!
# Empty common-web selections and the reflected pairing

Empty selections are valid instances of the general marked sewing.
They retain all original flags and already distinguish iterated reflected
pairings from associative stacking (BHPW §2.3, l.597–627;
F l.1191–1195, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

namespace MarkedSewing

variable {W V : BicoloredWeb} (F : WebPrefoam W) (G : WebPrefoam V) (red : Bool)

/-- Sew along no interval and no circle. All original regular edges and
circles are retained, with no additional marked points
(BHPW (2.18)–(2.19), l.597–620). -/
def empty : MarkedSewing F G red where
  Circle := Empty
  Interval := Empty
  circleLeft := ⟨Empty.elim, fun a => a.elim⟩
  circleRight := ⟨Empty.elim, fun a => a.elim⟩
  marksLeft _ := 0
  marksRight _ := 0
  intervalLeft := ⟨Empty.elim, fun a => a.elim⟩
  intervalRight := ⟨Empty.elim, fun a => a.elim⟩
  separatedLeft a := a.elim
  separatedRight a := a.elim

end MarkedSewing

namespace MarkedWebSewing

variable {W V U : BicoloredWeb} (F : WebPrefoam W) (G : WebPrefoam V)
  (H : WebPrefoam U)

/-- The empty common web has no vertices, intervals, circles or ports.
Its reflected binary output still reverses the second input
(BHPW §2.3, l.597–627). -/
def empty : MarkedWebSewing F G where
  sewing := MarkedSewing.empty F G
  Vertex := Empty
  vertexLeft := ⟨Empty.elim, fun a => a.elim⟩
  vertexRight := ⟨Empty.elim, fun a => a.elim⟩
  ends := ⟨fun x => x.1.elim, fun x => x.1.elim⟩
  ends_left v := v.elim
  ends_right v := v.elim
  ports_left p _ := p.2.1.elim
  ports_right p _ := p.2.1.elim

/-- Ordered blue sides are compatible on the empty common web
(BHPW Figure 1, l.478–487). -/
theorem empty_compatible : (empty F G).Compatible := fun v => v.elim

/-- An original second-input vertex retained by empty sewing
(BHPW (2.19), l.616–620). -/
def emptyRightVertex (v : V.Vertex) : (empty F G).outputWeb.Vertex :=
  .inr ⟨v, fun ⟨x, _⟩ => x.elim⟩

/-- Even with empty common webs and actual compatible output prefoams,
there is no associator for reflected sewing preserving a given
original third-input vertex. This is a restriction of the formal
operation, not a failure of stacking in BHPW §2.3, l.597–627. -/
theorem empty_no_reflected_associator (v : U.Vertex)
    (e : (empty ((empty F G).webPrefoam (empty_compatible F G)) H).outputWeb.toClosedWeb.Iso
      (empty F ((empty G H).webPrefoam (empty_compatible G H))).outputWeb.toClosedWeb)
    (he : e.vertex
      (emptyRightVertex ((empty F G).webPrefoam (empty_compatible F G)) H v) =
      emptyRightVertex F ((empty G H).webPrefoam (empty_compatible G H))
        (emptyRightVertex G H v)) : False := by
  exact no_reflected_associator_at_right_vertex (empty F G) (empty_compatible F G)
    (empty G H) (empty_compatible G H)
    (empty ((empty F G).webPrefoam (empty_compatible F G)) H)
    (empty F ((empty G H).webPrefoam (empty_compatible G H))) v
    (fun ⟨x, _⟩ => x.elim) (fun ⟨x, _⟩ => x.elim) (fun ⟨x, _⟩ => x.elim) e he

end MarkedWebSewing

end ExoticS4.Gl2.Blanchet
