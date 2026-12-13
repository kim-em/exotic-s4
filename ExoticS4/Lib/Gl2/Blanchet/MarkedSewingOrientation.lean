module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedWebPrefoam

/-!
# Orientation of induced marked sewings

The binary operation of `MarkedWebSewing` reflects its second prefoam.
Consequently a still-unsewn common vertex on that second prefoam cannot
be transported to the output and matched to the unchanged third prefoam
with its original flags. This distinguishes the reflected pairing from
stacking of incoming/outgoing foams in BHPW §2.3, l.597–627, and
F l.1191–1195, 1272–1283.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

variable {W V U : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  {H : WebPrefoam U} (D : MarkedWebSewing F G)

/-- External first-input flags keep their directions
(BHPW Figure 1, l.478–487, (2.19)–(2.20), l.616–627). -/
@[simp] theorem outputWeb_left_direction
    (v : {v : W.Vertex // v ∉ Set.range D.vertexLeft}) (k : Fin 3) :
    (D.outputWeb.ends (.inl v, k)).2 = (W.ends (v.val, k)).2 := rfl

/-- External second-input flags have reversed directions
(BHPW (2.19)–(2.20), l.616–627). -/
@[simp] theorem outputWeb_right_direction
    (v : {v : V.Vertex // v ∉ Set.range D.vertexRight}) (k : Fin 3) :
    (D.outputWeb.ends (.inr v, k)).2 = !(V.ends (v.val, k)).2 := rfl

/-- A remaining common trivalent vertex of `G` and `H` cannot induce a
marked sewing from the reflected output of `D` to unchanged `H`, with
the same original vertex matching. The obstruction already occurs on
the distinguished red flag, before regular subdivision or facet genera
(BHPW §2.3, l.597–627; F l.1191–1195, 1272–1283). -/
theorem no_induced_sewing_right (h : D.Compatible) (E : MarkedWebSewing G H)
    (v : E.Vertex) (hv : E.vertexLeft v ∉ Set.range D.vertexRight)
    (C : MarkedWebSewing (D.webPrefoam h) H) (c : C.Vertex)
    (hl : C.vertexLeft c = .inr ⟨E.vertexLeft v, hv⟩)
    (hr : C.vertexRight c = E.vertexRight v) : False := by
  have ho := C.ends_orientation c 0
  rw [hl, hr, D.outputWeb_right_direction, E.ends_orientation v 0] at ho
  exact (Bool.not_eq_self _).mp ho

/-- The two parenthesizations of the reflected binary operation
cannot have a web isomorphism preserving an external original vertex
of the third input: the left parenthesization reverses it once, the
right parenthesization twice. This concerns the unmodified reflected
operation, not incoming/outgoing stacking in BHPW §2.3, l.597–627. -/
theorem no_reflected_associator_at_right_vertex (hD : D.Compatible)
    (E : MarkedWebSewing G H) (hE : E.Compatible)
    (L : MarkedWebSewing (D.webPrefoam hD) H)
    (R : MarkedWebSewing F (E.webPrefoam hE)) (v : U.Vertex)
    (hvE : v ∉ Set.range E.vertexRight) (hvL : v ∉ Set.range L.vertexRight)
    (hvR : Sum.inr ⟨v, hvE⟩ ∉ Set.range R.vertexRight)
    (e : L.outputWeb.toClosedWeb.Iso R.outputWeb.toClosedWeb)
    (he : e.vertex (.inr ⟨v, hvL⟩) = .inr ⟨.inr ⟨v, hvE⟩, hvR⟩) : False := by
  have ho := congrArg Prod.snd (e.map_ends (.inr ⟨v, hvL⟩, 0))
  simp only [he] at ho
  change (!(!(U.ends (v, 0)).2)) = !(U.ends (v, 0)).2 at ho
  exact (Bool.not_eq_self _).mp ho

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
