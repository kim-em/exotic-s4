/-
Paper X l.5840–5869, 5975–6007, 6398–6416: the one-color pointed cable tensor.
-/
module

public import ExoticS4.Lib.Strict.RelativeFubiniNaturality
public import ExoticS4.Lib.Strict.TraceMap
public import ExoticS4.Lib.Homological.DGCat.RelativeBarLayers
public import ExoticS4.Lib.Homological.DGCat.RightBarCone

/-!
# Pointed cable sewing

Use the bar convention in which the polygon is contravariant in the exterior
and covariant at the matches. The handle is contravariant at the matches.
The inner tensor is over the common coefficient field in one color. The
cable legs are a residual action, which remains available after both tensors.
-/

@[expose] public section

namespace ExoticS4.Handles

open DGCat Strict TensorProduct
open Bimodule (Hom diagonal ofLeftModule)

variable {k : Type} [Field k]

/-- The empty return arrow represents the cable point at trace length zero
(X l.5857–5864, 5988–5994). Its marking is supplied by the geometric cut. -/
noncomputable def cableTracePoint {D : DGCat k} (T : DGFunctor D D) (e : D.Obj)
    (emptyReturn : (D.Hom e (T.obj e)).V) :
    (Trace.twistedComplex (diagonal D) T).V :=
  (Trace.insertZeroHom ((diagonal D).twist T) e).f emptyReturn

/-- The cable point is closed when the marked empty return arrow is closed
(X l.5990–5994). -/
theorem cableTracePoint_closed {D : DGCat k} (T : DGFunctor D D) (e : D.Obj)
    (emptyReturn : (D.Hom e (T.obj e)).V) (closed : (D.Hom e (T.obj e)).d emptyReturn = 0) :
    (Trace.twistedComplex (diagonal D) T).d (cableTracePoint T e emptyReturn) = 0 :=
  let insert := Trace.insertZeroHom ((diagonal D).twist T) e
  (insert.comm_apply emptyReturn).symm.trans
    ((congrArg insert.f closed).trans (map_zero insert.f))

/-- Trace insertion at length zero preserves the bidegree of the empty arrow
(X l.5860–5864, 5990–5994). -/
theorem cableTracePoint_deg {D : DGCat k} (T : DGFunctor D D) (e : D.Obj)
    (emptyReturn : (D.Hom e (T.obj e)).V)
    (degree : emptyReturn ∈ (D.Hom e (T.obj e)).deg 0 0) :
    cableTracePoint T e emptyReturn ∈ (Trace.twistedComplex (diagonal D) T).deg 0 0 :=
  (Trace.insertZeroHom ((diagonal D).twist T) e).deg_le 0 0 degree

variable {R E J : DGCat k}

/-- Carry the marked trace point to the cable-leg module and extend it from
the regular source, using the target action (X l.5988–5996). The chain map
`read` is the comparison at the cable vacuum after localization. -/
noncomputable def cableUnitOfTrace {D : DGCat k} (T : DGFunctor D D) (e : D.Obj)
    (emptyReturn : (D.Hom e (T.obj e)).V)
    (closed : (D.Hom e (T.obj e)).d emptyReturn = 0)
    (degree : emptyReturn ∈ (D.Hom e (T.obj e)).deg 0 0)
    (cable : J.LeftModule) (j : J.Obj)
    (read : GComplex.Hom (Trace.twistedComplex (diagonal D) T) (cable.obj j)) :
    (J.yoneda j).Hom cable :=
  cable.ofElement j (read.f (cableTracePoint T e emptyReturn))
    ((read.comm_apply _).symm.trans
      (by rw [cableTracePoint_closed T e emptyReturn closed, map_zero]))
    (read.deg_le 0 0 (cableTracePoint_deg T e emptyReturn degree))

/-- The regular source identity maps to the marked trace point
(X l.5990–5996). -/
theorem cableUnitOfTrace_id {D : DGCat k} (T : DGFunctor D D) (e : D.Obj)
    (emptyReturn : (D.Hom e (T.obj e)).V)
    (closed : (D.Hom e (T.obj e)).d emptyReturn = 0)
    (degree : emptyReturn ∈ (D.Hom e (T.obj e)).deg 0 0)
    (cable : J.LeftModule) (j : J.Obj)
    (read : GComplex.Hom (Trace.twistedComplex (diagonal D) T) (cable.obj j)) :
    ((cableUnitOfTrace T e emptyReturn closed degree cable j read).app j).f (J.id j) =
      read.f (cableTracePoint T e emptyReturn) :=
  cable.id_actL j _

/-- The inner tensor of X l.6401. In one color (B=k), while the action
of the two cable legs is indexed by (J). -/
noncomputable abbrev innerCable (handle : Bimodule E (scalar k)) (cable : J.LeftModule) :
    Bimodule E J :=
  handle.tensor (ofLeftModule cable)

/-- The outer tensor of X l.6401 with both residual actions. -/
noncomputable abbrev cleavedCable (polygon : Bimodule R E) (handle : Bimodule E (scalar k))
    (cable : J.LeftModule) : Bimodule R J :=
  polygon.tensor (innerCable handle cable)

/-- The same cable point induces both bar maps. Strict naturality gives the
exterior and cable-leg action laws on all words (X l.6398–6416). -/
noncomputable def cleavedCableMap (polygon : Bimodule R E) (handle : Bimodule E (scalar k))
    {source target : J.LeftModule} (unit : source.Hom target) :
    Hom (cleavedCable polygon handle source) (cleavedCable polygon handle target) :=
  (Hom.id polygon).tensor ((Hom.id handle).tensor (Bimodule.ofLeftModuleHom unit))

/-- At zero lengths in both bars, the pointed map acts only on the cable
entry. In particular the exterior and match objects are unchanged
(X l.5988–5994, 6448–6453). -/
theorem cleavedCableMap_pair (polygon : Bimodule R E) (handle : Bimodule E (scalar k))
    {source target : J.LeftModule} (unit : source.Hom target)
    (r : R.Obj) (m : E.Obj) (j : J.Obj)
    (p : (polygon.obj r m).V) (q : (handle.obj m (scalarObj k)).V)
    (z : (source.obj j).V) :
    ((cleavedCableMap polygon handle unit).app r j).f
      ((barPair ((innerCable handle source).right j) (polygon.left r) m).f
        ((barPair ((ofLeftModule source).right j) (handle.left m) (scalarObj k)).f
          (z ⊗ₜ[k] q) ⊗ₜ[k] p)) =
      (barPair ((innerCable handle target).right j) (polygon.left r) m).f
        ((barPair ((ofLeftModule target).right j) (handle.left m) (scalarObj k)).f
          ((unit.app j).f z ⊗ₜ[k] q) ⊗ₜ[k] p) :=
  (Hom.tensor_pair (Hom.id polygon)
    ((Hom.id handle).tensor (Bimodule.ofLeftModuleHom unit)) r j m _ p).trans
    (congrArg (fun value =>
      (barPair ((innerCable handle target).right j) (polygon.left r) m).f (value ⊗ₜ[k] p))
      (Hom.tensor_pair (Hom.id handle) (Bimodule.ofLeftModuleHom unit) m j (scalarObj k) z q))

/-- The pointing square commutes under reassociation as a map of bimodules
(X l.6398–6403). Both cuts use the same map of cable-leg modules. -/
theorem cleavedCableMap_reassociate (polygon : Bimodule R E)
    (handle : Bimodule E (scalar k)) {source target : J.LeftModule} (unit : source.Hom target) :
    (Bimodule.associatorInvHom polygon handle (ofLeftModule target)).comp
        (cleavedCableMap polygon handle unit) =
      ((Hom.id (polygon.tensor handle)).tensor (Bimodule.ofLeftModuleHom unit)).comp
        (Bimodule.associatorInvHom polygon handle (ofLeftModule source)) := by
  simpa only [cleavedCableMap, Hom.tensor_id] using
    Bimodule.associatorInvHom_natural (Hom.id polygon) (Hom.id handle)
      (Bimodule.ofLeftModuleHom unit)

/-- Sew the actual cofiber of the cable-leg module map, retaining the exterior
and cable-leg actions (X l.5975–6007, 6448–6451). -/
noncomputable def cleavedCableCofiber (polygon : Bimodule R E)
    (handle : Bimodule E (scalar k)) {source target : J.LeftModule} (unit : source.Hom target) :
    Bimodule R J :=
  polygon.tensor (handle.tensor (Bimodule.ofLeftModuleHom unit).cofiber)

/-- At every exterior argument, the sewn cofiber compares to the cone of the
same unit map in the other bar order (X l.6401, 6448–6451). -/
noncomputable def cleavedCableCofiberComparison (polygon : Bimodule R E)
    (handle : Bimodule E (scalar k)) {source target : J.LeftModule} (unit : source.Hom target)
    (r : R.Obj) (j : J.Obj) :
    GComplex.Hom ((cleavedCableCofiber polygon handle unit).obj r j)
      (GComplex.cone (barMapRight ((Bimodule.ofLeftModuleHom unit).right j)
        ((polygon.tensor handle).left r))) :=
  (rightBarCone ((Bimodule.ofLeftModuleHom unit).right j) ((polygon.tensor handle).left r)).comp
    ((Bimodule.associatorInvHom polygon handle (Bimodule.ofLeftModuleHom unit).cofiber).app r j)

/-- Sewing the pointed cofiber computes the ordinary cone objectwise
(X l.6448–6451). -/
theorem cleavedCableCofiberComparison_quasiIso (polygon : Bimodule R E)
    (handle : Bimodule E (scalar k)) {source target : J.LeftModule} (unit : source.Hom target)
    (r : R.Obj) (j : J.Obj) : (cleavedCableCofiberComparison polygon handle unit r j).QuasiIso := by
  apply GComplex.Hom.quasiIso_of_bijective
  exact (rightBarCone_bijective ((Bimodule.ofLeftModuleHom unit).right j)
    ((polygon.tensor handle).left r)).comp
    ⟨Bimodule.BarReassociate.assocV_injective polygon handle
        (Bimodule.ofLeftModuleHom unit).cofiber r j,
      Bimodule.BarReassociate.assocV_surjective polygon handle
        (Bimodule.ofLeftModuleHom unit).cofiber r j⟩

end ExoticS4.Handles
