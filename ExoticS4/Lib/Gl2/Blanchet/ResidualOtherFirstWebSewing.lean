module

public import ExoticS4.Lib.Gl2.Blanchet.ResidualRightOpenWebSewing
public import ExoticS4.Lib.Gl2.Blanchet.ResidualOtherFirstSewing

/-!
# The other first open-web composite

The simultaneous original data determine the actual middle/third
composite, with both colors, the original cyclic flags and ordered
binding compatibility. Original first-family whole circles are restored
before this sewing (BHPW Figure 1, l.478–487, 616–627;
F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ResidualRightOpenWebSewing

variable {W V U : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {H : WebPrefoam U}
  {D : MarkedWebSewing F G} (E : ResidualRightOpenWebSewing D H)

/-- Construct the other actual first open sewing from the simultaneous
original data. Its common flags keep their cyclic order, including
all regular boundary points (BHPW Figure 1, l.478–487, 616–627). -/
def otherFirst : MarkedWebSewing G H where
  sewing red := (E.sewing red).otherFirst
  Vertex := E.Vertex
  vertexLeft := E.vertexLeft
  vertexRight := E.vertexRight
  ends := E.ends
  ends_left v k := ((E.sewing _).otherFirstIntervals_endpoint _ _).trans (E.ends_left v k)
  ends_right := E.ends_right
  ports_left p hp := ((E.sewing _).otherFirstIntervals_endpoint _ _).trans (E.ports_left p hp)
  ports_right := E.ports_right

/-- The other first sewing inherits the original ordered blue sides;
no compatibility hypothesis on an intermediate composite is required
(BHPW Figure 1, l.478–487, 616–627). -/
theorem otherFirst_compatible (hE : E.Compatible) : E.otherFirst.Compatible := hE

/-- The actual middle/third open prefoam is constructed before the
first family is sewn, rather than supplied as an associativity input
(BHPW (2.19), l.616–627). -/
def otherFirstPrefoam (hE : E.Compatible) : WebPrefoam E.otherFirst.outputWeb :=
  E.otherFirst.webPrefoam (E.otherFirst_compatible hE)

end ExoticS4.Gl2.Blanchet.ResidualRightOpenWebSewing
