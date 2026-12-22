/- Exact attachment of the exterior web to crossing leaves (F l.1189–1195, 1272–1282). -/
module

public import ExoticS4.Lib.Movie.SmoothExteriorWeb
public import ExoticS4.Lib.Movie.SmoothCrossingSmoothing

/-!
# Crossing ports as actual exterior-web ends

The physical port is first formed in the original square. The inverse of
the original blue endpoint bijection selects its exterior arc. The proved
attachment-color comparison identifies the checkerboard end of that same
arc; thus no independently chosen boundary permutation is used.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology

variable {L : FramedLink} {p : LinkPole L}
    {K : projectionVertices L p → Set (ℝ × ℝ)}
    {hK : ∀ v, IsVertexSquare L p v (K v)}
    {hdisj : Pairwise (fun v w => Disjoint (K v) (K w))}

variable (c : Crossing L p) {v : projectionVertices L p} {δ : ℝ}
    (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (hKv : K v = crossingParametrization c '' Metric.closedBall (crossingParameter c) δ)

/-- The original marked physical crossing port as an element of the
actual whole-square port set (F l.1189–1195, 1272–1275). -/
def crossingSquarePort (color : Fin 4 → ZMod 2) (i : Fin 2 ⊕ Fin 2) : squarePorts L p K :=
  ⟨crossingMarkedPort c color δ i, mem_iUnion.mpr ⟨v,
    hKv.symm ▸ clockwiseCrossingSide_mem_frontier c hδ ht _ (by simpa only [abs_zero] using hδ.le),
    ⟨_, (crossingMarkedPort_eq_projected_source c color δ i).symm⟩⟩⟩

/-- Every marked port selects its original blue exterior arc and its
original initial/final endpoint (F l.1189–1195, 1272–1275). -/
def crossingExteriorEnd (color : Fin 4 → ZMod 2) (i : Fin 2 ⊕ Fin 2) :
    ExteriorArc (K := K) (hK := hK) (hdisj := hdisj) × Bool :=
  exteriorPortEquiv.symm (crossingSquarePort c hδ ht hKv color i)

/-- The selected original endpoint is the specified physical port,
as an equality in the original port subtype
(F l.1189–1195, 1272–1275). -/
theorem exteriorPort_crossingExteriorEnd (color : Fin 4 → ZMod 2) (i : Fin 2 ⊕ Fin 2) :
    exteriorPort (crossingExteriorEnd (hK := hK) (hdisj := hdisj) c hδ ht hKv color i) =
      crossingSquarePort c hδ ht hKv color i :=
  exteriorPortEquiv.apply_symm_apply _

/-- Distinct marked labels select distinct actual physical ports
(F l.1189–1195, 1272–1275). -/
theorem crossingSquarePort_injective (color : Fin 4 → ZMod 2) :
    Injective (crossingSquarePort c hδ ht hKv color) :=
  fun _ _ h => crossingMarkedPort_injective c color hδ ht (congrArg Subtype.val h)

variable
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (hcolors : ∀ j, crossingSectorParity c hδ htrace j ≠
      crossingSectorParity c hδ htrace (j + 3))

include hcolors

/-- An outgoing marked crossing label is attached to the incoming
checkerboard end of exactly its selected original exterior arc
(F l.1189–1195, 1272–1282). -/
theorem exteriorWebPort_crossing_out (i : Fin 2) :
    let color := clockwiseCrossingSectorParity c hδ htrace
    let a := (crossingExteriorEnd (hK := hK) (hdisj := hdisj) c hδ ht hKv color
      (Sum.inl i)).1
    exteriorWebPort (a, false) = crossingSquarePort c hδ ht hKv color (Sum.inl i) := by
  exact let color := clockwiseCrossingSectorParity c hδ htrace
    let e := crossingExteriorEnd (hK := hK) (hdisj := hdisj) c hδ ht hKv color (Sum.inl i)
    let he := exteriorPort_crossingExteriorEnd (hK := hK) (hdisj := hdisj)
      c hδ ht hKv color (Sum.inl i)
    (e.1.checkerboardExteriorPortEquiv_crossing_out c hδ ht hKv htrace hcolors i e.2
      (congrArg Subtype.val he)).trans he

/-- An incoming marked crossing label attaches to the outgoing
checkerboard end of its selected original exterior arc
(F l.1189–1195, 1272–1282). -/
theorem exteriorWebPort_crossing_in (i : Fin 2) :
    let color := clockwiseCrossingSectorParity c hδ htrace
    let a := (crossingExteriorEnd (hK := hK) (hdisj := hdisj) c hδ ht hKv color
      (Sum.inr i)).1
    exteriorWebPort (a, true) = crossingSquarePort c hδ ht hKv color (Sum.inr i) := by
  exact let color := clockwiseCrossingSectorParity c hδ htrace
    let e := crossingExteriorEnd (hK := hK) (hdisj := hdisj) c hδ ht hKv color (Sum.inr i)
    let he := exteriorPort_crossingExteriorEnd (hK := hK) (hdisj := hdisj)
      c hδ ht hKv color (Sum.inr i)
    (e.1.checkerboardExteriorPortEquiv_crossing_in c hδ ht hKv htrace hcolors i e.2
      (congrArg Subtype.val he)).trans he

/-- No two outgoing crossing slots attach to the same incoming exterior
end (F l.1189–1195, 1272–1282). -/
theorem crossing_out_exterior_injective :
    Injective (fun i : Fin 2 =>
      (crossingExteriorEnd (hK := hK) (hdisj := hdisj) c hδ ht hKv
        (clockwiseCrossingSectorParity c hδ htrace) (Sum.inl i)).1) := by
  intro i j h
  exact Sum.inl_injective (crossingSquarePort_injective c hδ ht hKv _
    ((exteriorWebPort_crossing_out c hδ ht hKv htrace hcolors i).symm.trans
      ((congrArg (fun a => exteriorWebPort (a, false)) h).trans
        (exteriorWebPort_crossing_out c hδ ht hKv htrace hcolors j))))

/-- No two incoming crossing slots attach to the same outgoing exterior
end (F l.1189–1195, 1272–1282). -/
theorem crossing_in_exterior_injective :
    Injective (fun i : Fin 2 =>
      (crossingExteriorEnd (hK := hK) (hdisj := hdisj) c hδ ht hKv
        (clockwiseCrossingSectorParity c hδ htrace) (Sum.inr i)).1) := by
  intro i j h
  exact Sum.inr_injective (crossingSquarePort_injective c hδ ht hKv _
    ((exteriorWebPort_crossing_in c hδ ht hKv htrace hcolors i).symm.trans
      ((congrArg (fun a => exteriorWebPort (a, true)) h).trans
        (exteriorWebPort_crossing_in c hδ ht hKv htrace hcolors j))))

/-- At a marked outgoing crossing port, either actual smoothing and the
selected incoming exterior end have exactly the same physical point
(F l.1189–1195, 1272–1282). -/
theorem crossingSmoothingMap_exterior_out (oriented : Bool) (i : Fin 2) :
    let color := clockwiseCrossingSectorParity c hδ htrace
    let e := crossingSmoothingEndpointOrder c color oriented (Sum.inl i)
    let a := (crossingExteriorEnd (hK := hK) (hdisj := hdisj) c hδ ht hKv color
      (Sum.inl i)).1
    crossingSmoothingMap c δ oriented (e.1, if e.2 then 1 else 0) =
      (exteriorWebPort (a, false)).val :=
  (crossingSmoothingMap_endpoint c (clockwiseCrossingSectorParity c hδ htrace)
    δ oriented (Sum.inl i)).trans
      (congrArg Subtype.val (exteriorWebPort_crossing_out c hδ ht hKv htrace hcolors i)).symm

/-- The corresponding physical equality at a marked incoming crossing
port retains the selected outgoing exterior end
(F l.1189–1195, 1272–1282). -/
theorem crossingSmoothingMap_exterior_in (oriented : Bool) (i : Fin 2) :
    let color := clockwiseCrossingSectorParity c hδ htrace
    let e := crossingSmoothingEndpointOrder c color oriented (Sum.inr i)
    let a := (crossingExteriorEnd (hK := hK) (hdisj := hdisj) c hδ ht hKv color
      (Sum.inr i)).1
    crossingSmoothingMap c δ oriented (e.1, if e.2 then 1 else 0) =
      (exteriorWebPort (a, true)).val :=
  (crossingSmoothingMap_endpoint c (clockwiseCrossingSectorParity c hδ htrace)
    δ oriented (Sum.inr i)).trans
      (congrArg Subtype.val (exteriorWebPort_crossing_in c hδ ht hKv htrace hcolors i)).symm

end ExoticS4.Movie.SmoothSphericalCrossings
