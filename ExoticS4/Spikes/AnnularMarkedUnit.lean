module

public import ExoticS4.Lib.Annular.MarkedWireCut
public import ExoticS4.Spikes.AnnularUnit

/-!
# The empty annular core under marked excision

X 4342–4343 uses the scalar complex of the zero-foot disk, sewn at
the actual vacuum of the two-bank face.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Annular

open DGCat Strict Hochschild

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R] {P : Pigments R}
  {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
  {F : FaceTheory k o cut T} {C : S.ProductCollar}

/-- Marked excision turns a unit-preserving zero-foot bank presentation into
the scalar comparison at the geometric vacuum (X 4342–4343). -/
theorem markedEmptyUnit_quasiIso (hT : Transcendental k P.teeVal) (r : Matching 0)
    (E : MarkedExcision F C)
    (disk : GComplex.Hom (Unreduced.relativeComplex (foamMatchingDisk (k := k) P r))
      (E.bands.relTensorHom E.negative E.positive E.vacuum E.vacuum))
    (hdisk : disk.QuasiIso)
    (mark : disk.f (zeroFeetFoamCycle (k := k) (P := P) r) =
      E.bands.relTensorUnit E.negative E.positive E.vacuum) :
    (emptyScalarMap (F.C.Hom F.vacObj F.vacObj) (F.C.id F.vacObj)
      (F.C.id_deg F.vacObj) (F.C.id_closed F.vacObj)).QuasiIso := by
  let sew := E.vacuumHom.comp disk
  refine geometricEmptyUnit_quasiIso hT r F.vacObj sew ?_ ?_
  · rw [GComplex.Hom.QuasiIso,
      show sew.mapH = E.vacuumHom.mapH.comp disk.mapH from
        LinearMap.ext (GComplex.Hom.mapH_comp E.vacuumHom disk)]
    exact E.vacuumHom_quasiIso.comp hdisk
  · exact (congrArg E.vacuumHom.f mark).trans E.vacuumHom_unit

end ExoticS4.Gl2.Annular
