module

public import ExoticS4.Lib.Gl2.Blanchet.ResidualOtherFirstSelections
public import ExoticS4.Lib.Gl2.Blanchet.ResidualOtherFirstWebSewing

/-!
# The actual second sewing in the other bracketing

Sew the original first input to the constructed middle/third composite.
The first-family whole circles, separated intervals, cyclic flags and
ordered blue sides are all induced from the original data
(BHPW Figure 1, l.478–487, 616–627; F l.1213–1219, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ResidualRightOpenWebSewing

open WebPrefoam.MarkedBoundary

variable {W V U : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V} {H : WebPrefoam U}
  {D : MarkedWebSewing F G} (E : ResidualRightOpenWebSewing D H)

/-- The actual first-family regular sewing on the constructed other
first composite (BHPW (2.19), l.616–627). -/
def otherSecondSewing (hE : E.Compatible) (red : Bool) :
    MarkedSewing F (E.otherFirstPrefoam hE) red where
  Circle := (D.sewing red).Circle
  Interval := (D.sewing red).Interval
  circleLeft := (D.sewing red).circleLeft
  circleRight := E.otherFirst.outputCircleSelection red (E.sewing red).otherResidualCircleIndices
  marksLeft := (D.sewing red).marksLeft
  marksRight := E.otherFirst.outputCircleMarks red (E.sewing red).otherResidualCircleIndices
  intervalLeft := (D.sewing red).intervalLeft
  intervalRight := E.otherFirst.outputLeftSelection (E.otherFirst_compatible hE) red
    (E.sewing red).otherResidualCircleIndices (E.sewing red).otherResidualIntervals
    (E.sewing red).otherResidualIntervals_disjoint (E.sewing red).otherResidualIntervals_avoids
  separatedLeft := (D.sewing red).separatedLeft
  separatedRight := E.otherFirst.outputLeftSelection_separated (E.otherFirst_compatible hE) red
    (E.sewing red).otherResidualCircleIndices (E.sewing red).otherResidualIntervals
    (E.sewing red).otherResidualIntervals_disjoint (E.sewing red).otherResidualIntervals_avoids
    (E.sewing red).otherResidualIntervals_separated

/-- First-family middle vertices are external to the other first sewing
(BHPW Figure 1, l.478–487, 616–627). -/
theorem otherTargetExternal (v : D.Vertex) : D.vertexRight v ∉ Set.range E.vertexLeft := by
  rintro ⟨e, he⟩
  exact E.sourceExternal e ⟨v, he.symm⟩

/-- Include the first-family middle vertices in the actual other first
output, retaining their original cyclic flags (BHPW l.478–487, 616–627). -/
def otherTargetVertex : D.Vertex ↪ E.otherFirst.outputWeb.Vertex where
  toFun v := .inl ⟨D.vertexRight v, E.otherTargetExternal v⟩
  inj' _ _ he := D.vertexRight.injective (congrArg Subtype.val (Sum.inl.inj he))

/-- Every target flag of the actual second sewing is the same cyclic
flag at its induced external vertex (BHPW l.478–487, 616–627). -/
theorem otherSecond_ends_right (hE : E.Compatible) (v : D.Vertex) (k : Fin 3) :
    (E.otherSecondSewing hE (D.ends (v, k)).1).endpointRight
        (D.ends (v, k)).2.1 (D.ends (v, k)).2.2 =
      some (E.otherFirst.outputWeb.ends (E.otherTargetVertex v, k)) := by
  have hx := D.ends_right v k
  have hb := (D.sewing (D.ends (v, k)).1).endpointRight_color hx
  have ht := E.otherFirst.outputLeftSelection_endpoint_ordered (E.otherFirst_compatible hE)
    (D.ends (v, k)).1 (E.sewing _).otherResidualCircleIndices (E.sewing _).otherResidualIntervals
    (E.sewing _).otherResidualIntervals_disjoint (E.sewing _).otherResidualIntervals_avoids
    (D.ends (v, k)).2.1 ⟨D.vertexRight v, E.otherTargetExternal v⟩ k
    (by
      rw [hb.2]
      exact ((E.sewing _).otherResidualIntervals_endpoint
        (D.ends (v, k)).2.1 (!(D.ends (v, k)).2.2)).trans hx)
  rw [hb.2] at ht
  exact ht

/-- The full other second open sewing, with source the original first
prefoam and target the constructed middle/third prefoam. No intermediate
incidence or sewing is supplied (BHPW Figure 1, l.478–487, 616–627). -/
def otherSecond (hE : E.Compatible) : MarkedWebSewing F (E.otherFirstPrefoam hE) where
  sewing := E.otherSecondSewing hE
  Vertex := D.Vertex
  vertexLeft := D.vertexLeft
  vertexRight := E.otherTargetVertex
  ends := D.ends
  ends_left := D.ends_left
  ends_right := E.otherSecond_ends_right hE
  ports_left := D.ports_left
  ports_right := by
    intro p hp
    exact (E.otherFirst.outputLeftSelection_port_iff (E.otherFirst_compatible hE) p.1
      (E.sewing _).otherResidualCircleIndices (E.sewing _).otherResidualIntervals
      (E.sewing _).otherResidualIntervals_disjoint (E.sewing _).otherResidualIntervals_avoids
      p.2.1 (!p.2.2)).mpr
        (((E.sewing _).otherResidualIntervals_endpoint p.2.1 (!p.2.2)).trans (D.ports_right p hp))

/-- The other second sewing inherits the first family's original
ordered blue sides on the actual constructed target
(BHPW Figure 1, l.478–487, 616–627). -/
theorem otherSecond_compatible (h : D.Compatible) (hE : E.Compatible) :
    (E.otherSecond hE).Compatible := by
  intro v s
  obtain ⟨k, hc, ha, hb⟩ := h v s
  refine ⟨k, hc, ha, ?_⟩
  exact E.otherFirst.blueEdgeAt_left_flag (E.otherFirst_compatible hE)
    ⟨D.vertexRight v, E.otherTargetExternal v⟩ s k
    (((D.sewing (D.ends (v, k)).1).endpointRight_color (D.ends_right v k)).1.trans hc) hb

/-- The second bracketing is an actual open prefoam built from the
same original selections, markings and ordered sides as the first
(BHPW (2.19), l.616–627; F l.1213–1219). -/
def otherIteratedPrefoam (h : D.Compatible) (hE : E.Compatible) :
    WebPrefoam (E.otherSecond hE).outputWeb :=
  (E.otherSecond hE).webPrefoam (E.otherSecond_compatible h hE)

end ExoticS4.Gl2.Blanchet.ResidualRightOpenWebSewing
