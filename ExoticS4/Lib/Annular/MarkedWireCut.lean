module

public import ExoticS4.Lib.Gluing.MarkedCylinderHom
public import ExoticS4.Lib.Gluing.MarkedExcisionReading
public import ExoticS4.Lib.Strict.TraceConeIdentity

/-!
# Homs and residue on a marked annular cut

For X 4406–4408 and 4430–4435, the two endpoint evaluations determine
which geometric Hom receives the cyclic disk bar. The coefficient
placement and reduction use the two-sided bar for the residue map.
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedExcision

open DGCat Strict TensorProduct

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation}
  {T : ThomModel} {S : cut.Seam} {F : FaceTheory k o cut T} {C : S.ProductCollar}

set_option backward.isDefEq.respectTransparency false

/-- The two-sided cut Hom maps into the independent face Hom between the
two placed endpoints, including when their lifted profiles differ
(F 561–576, X 4406–4408). -/
def readHom (E : MarkedExcision F C) {s t : F.Link} {p q : E.bands.Conf}
    {a : S.PieceTangle .neg (E.profile p)} {b : S.PieceTangle .pos (E.profile p)}
    {a' : S.PieceTangle .neg (E.profile q)} {b' : S.PieceTangle .pos (E.profile q)}
    (hs : C.Reading s (E.profile p) a b) (ht : C.Reading t (E.profile q) a' b') :
    GComplex.Hom
      (E.bands.relTensorHom E.negative E.positive (E.readingObj p a b) (E.readingObj q a' b'))
      (F.C.Hom (F.obj s) (F.obj t)) :=
  (F.C.castHom (E.compare_obj _ _ _ _ hs) (E.compare_obj _ _ _ _ ht)).comp
    (E.compare.map (E.readingObj p a b) (E.readingObj q a' b'))

private theorem cast_quasiIso {D : DGCat k} {a a' b b' : D.Obj} (ha : a = a') (hb : b = b') :
    (D.castHom ha hb).QuasiIso := by
  cases ha
  cases hb
  exact (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id

private theorem comp_quasiIso {A B D : GComplex k} {f : GComplex.Hom A B}
    {g : GComplex.Hom B D} (hg : g.QuasiIso) (hf : f.QuasiIso) : (g.comp f).QuasiIso := by
  rw [GComplex.Hom.QuasiIso,
    show (g.comp f).mapH = g.mapH.comp f.mapH from LinearMap.ext (GComplex.Hom.mapH_comp g f)]
  exact hg.comp hf

/-- Finite cut reduction gives the comparison on the Hom at the actual ends
(F 567–576, X 4406–4408). -/
theorem readHom_quasiIso (E : MarkedExcision F C) {s t : F.Link} {p q : E.bands.Conf}
    {a : S.PieceTangle .neg (E.profile p)} {b : S.PieceTangle .pos (E.profile p)}
    {a' : S.PieceTangle .neg (E.profile q)} {b' : S.PieceTangle .pos (E.profile q)}
    (hs : C.Reading s (E.profile p) a b) (ht : C.Reading t (E.profile q) a' b') :
    (E.readHom hs ht).QuasiIso :=
  comp_quasiIso (cast_quasiIso _ _) (E.compare_ff _ _)

/-- The Hom comparison carries the exact marked product band, with its
specified boundary coefficients, to their insertion in the exterior
(F 578–586, X 4430–4433). -/
theorem readHom_insert (E : MarkedExcision F C) {s t : F.Link} {p q : E.bands.Conf}
    {a : S.PieceTangle .neg (E.profile p)} {b : S.PieceTangle .pos (E.profile p)}
    {a' : S.PieceTangle .neg (E.profile q)} {b' : S.PieceTangle .pos (E.profile q)}
    (hs : C.Reading s (E.profile p) a b) (ht : C.Reading t (E.profile q) a' b')
    (band : C.BandTangle (E.profile p) (E.profile q)) :
    (E.readHom hs ht).comp (E.bands.relTensorInsert E.negative E.positive
        (E.readingObj p a b) (E.readingObj q a' b') (E.bandObj p q band)) =
      E.insertAtEnds hs ht band := rfl

/-- A disk model of the two-sided cut Hom at two placed ends maps into the geometric
face. This can use the normalized curved Hochschild model after identifying
it with the boundary Hom (F 574–576, X 4406–4418). -/
theorem diskHom_quasiIso (E : MarkedExcision F C) {s t : F.Link} {p q : E.bands.Conf}
    {a : S.PieceTangle .neg (E.profile p)} {b : S.PieceTangle .pos (E.profile p)}
    {a' : S.PieceTangle .neg (E.profile q)} {b' : S.PieceTangle .pos (E.profile q)}
    (hs : C.Reading s (E.profile p) a b) (ht : C.Reading t (E.profile q) a' b')
    {K : GComplex k} (disk : GComplex.Hom K
      (E.bands.relTensorHom E.negative E.positive (E.readingObj p a b) (E.readingObj q a' b')))
    (hdisk : disk.QuasiIso) : ((E.readHom hs ht).comp disk).QuasiIso :=
  comp_quasiIso (E.readHom_quasiIso hs ht) hdisk

/-- The vacuum comparison uses the two empty boundaries and maps into the face
vacuum by the canonical identification from the empty collar
(F 607–609, X 4342–4343). -/
def vacuumHom (E : MarkedExcision F C) :
    GComplex.Hom (E.bands.relTensorHom E.negative E.positive E.vacuum E.vacuum)
      (F.C.Hom F.vacObj F.vacObj) :=
  (F.C.castHom E.compare_vacuum E.compare_vacuum).comp (E.compare.map E.vacuum E.vacuum)

/-- The vacuum cut comparison is a quasi-isomorphism (X 4342–4343). -/
theorem vacuumHom_quasiIso (E : MarkedExcision F C) : E.vacuumHom.QuasiIso :=
  comp_quasiIso (cast_quasiIso _ _) (E.compare_ff _ _)

/-- The vacuum sewing carries the actual relative unit to the face identity
(F 569–572, X 4342–4343). -/
theorem vacuumHom_unit (E : MarkedExcision F C) :
    E.vacuumHom.f (E.bands.relTensorUnit E.negative E.positive E.vacuum) = F.C.id F.vacObj :=
  E.compare_vacuum_id

section ResidueBead

open Trace

variable {D : DGCat k} {straight bead : D.Obj}

/-- In the common residue disk, the bead primitive evaluates to the difference of
the bead cycle and the geometric straight-core identity. The disk comparison
is tested at the straight insertion before sewing (X 4430–4433). -/
theorem readHom_residueBead (E : MarkedExcision F C) {t : F.Link} {p : E.bands.Conf}
    {a : S.PieceTangle .neg (E.profile p)} {b : S.PieceTangle .pos (E.profile p)}
    (ht : C.Reading t (E.profile p) a b) (B : Trace.ResidueBead straight bead)
    (disk : GComplex.Hom (Trace.complex (Bimodule.diagonal D))
      (E.bands.relTensorHom E.negative E.positive (E.readingObj p a b) (E.readingObj p a b)))
    (mark : disk.f (Trace.insertZero (Bimodule.diagonal D) straight (D.id straight)) =
      E.bands.relTensorUnit E.negative E.positive (E.readingObj p a b)) :
    let close := (E.readHom ht ht).comp disk
    let Δ := Bimodule.diagonal D
    (F.C.Hom (F.obj t) (F.obj t)).d (close.f (Trace.normalize Δ B.rawPrimitive)) =
      close.f (Trace.normalize Δ B.rawCycle) - F.C.id (F.obj t) := by
  let Δ := Bimodule.diagonal D
  let close := (E.readHom ht ht).comp disk
  have h := B.sew_boundary (Trace.idPushCoefficient Δ)
  rw [Trace.pushHom_id] at h
  change (Trace.complex Δ).d (Trace.normalize Δ B.rawPrimitive) =
    Trace.normalize Δ B.rawCycle - Trace.insertZero Δ straight (D.id straight) at h
  have hm : close.f (Trace.insertZero Δ straight (D.id straight)) = F.C.id (F.obj t) :=
    (congrArg (E.readHom ht ht).f mark).trans (E.compare_reading_id ht)
  exact (close.comm_apply _).symm.trans ((congrArg close.f h).trans ((map_sub close.f _ _).trans
    (congrArg (_ - ·) hm)))

end ResidueBead

end ExoticS4.MarkedExcision
