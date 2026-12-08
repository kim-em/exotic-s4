module

public import ExoticS4.Paper.GeometricDetectionModules
public import ExoticS4.Lib.Gluing.MarkedExcisionReading

/-!
# Horizontal sheet stacks in a marked bank reading

X 6498–6523, 8096–8125 and F 561–574. Compose the sheets in the relative
bank category at a presentation of the empty link. Reading that word by
the marked dg functor computes the unlocalized face endomorphism.
-/

@[expose] public noncomputable section

namespace ExoticS4.SeamVolume

open DGCat

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
  {S : VacuumSewing G K pin} {M : PolygonData S}

/-- A single presentation of the page vacuum and the eight core and eleven
slot endomorphisms in the relative category. The local tests refer to the
ordinary contractions of the cut disks on the original face (X 8097–8113,
8121–8123). The opposite cable ends are kept separate. -/
structure BankSheetReading (c : SheetCuts M) {seam : K.cutY.Seam}
    {collar : seam.ProductCollar} (B : MarkedBanks k S.eval.thom collar) where
  /-- Signed placement of bank strings into the original face (F 561–574). -/
  reading : B.Reading S.eval.face
  /-- The common cut profile of the page vacuum. -/
  profile : B.bands.Conf
  /-- The vacuum tangle on the negative bank. -/
  neg : seam.PieceTangle .neg (B.profile profile)
  /-- The vacuum tangle on the positive bank. -/
  pos : seam.PieceTangle .pos (B.profile profile)
  ends : collar.Reading S.eval.face.vac (B.profile profile) neg pos
  /-- Eight core sheet identities in the relative bank category (X 8098–8106). -/
  core : ∀ _ : Fin 8, ((B.bands.relTensor B.negative B.positive).Hom
    ⟨profile, B.negObj profile neg, B.posObj profile pos⟩
    ⟨profile, B.negObj profile neg, B.posObj profile pos⟩).H
  /-- Eleven paired slot identities in the relative bank category (X 8106–8113). -/
  slot : ∀ _ : Fin 11, ((B.bands.relTensor B.negative B.positive).Hom
    ⟨profile, B.negObj profile neg, B.posObj profile pos⟩
    ⟨profile, B.negObj profile neg, B.posObj profile pos⟩).H
  core_read : ∀ i, endMap reading.functor (reading.atEnds _ _ _ _ ends) (core i) =
    ((c.cores i).map DiskCut.ordinary).sum.2
  slot_read : ∀ e, endMap reading.functor (reading.atEnds _ _ _ _ ends) (slot e) =
    ((c.slots e).map DiskCut.ordinary).sum.2

namespace BankSheetReading

variable {c : SheetCuts M} {seam : K.cutY.Seam} {collar : seam.ProductCollar}
  {B : MarkedBanks k S.eval.thom collar} (r : BankSheetReading c B)

/-- Relative bank category in which the sheet words are composed (F 561–574). -/
abbrev node := B.bands.relTensor B.negative B.positive

/-- The bank presentation of the original page vacuum (X 8121–8123). -/
abbrev pt : (node (B := B)).Obj :=
  ⟨r.profile, B.negObj _ r.neg, B.posObj _ r.pos⟩

/-- The unnormalized word in the relative category, before applying the
face functor or inverting any trace (X 8097–8113). -/
def word (b : Bool) :=
  sheetWord (node (B := B)) r.pt r.core r.slot b

/-- Reading the whole bank word agrees with the signed stack on the original
face. This uses functoriality on the cable composite and on every letter,
including the identity when starting a stack (X 8097–8123, F 561–574). -/
theorem read_word (b : Bool) :
    endMap r.reading.functor (r.reading.atEnds _ _ _ _ r.ends) (r.word b) = c.faceStack b :=
  map_sheetWord (endMap r.reading.functor (r.reading.atEnds _ _ _ _ r.ends))
    (endMap_id _ _) (endMap_mul _ _) _ _ _ _ (fun i => (r.core_read i).trans
    (congrArg Prod.snd (DiskCut.sum_signed (c.cores i))).symm)
    (fun e => (r.slot_read e).trans
    (congrArg Prod.snd (DiskCut.sum_signed (c.slots e))).symm) b

/-- Attach each relative word to the unlocalized empty filling, in the
negative module of the given geometric face (X 8116–8123). -/
def onPage (b : Bool) :=
  onEmpty (S := S) (endMap r.reading.functor (r.reading.atEnds _ _ _ _ r.ends) (r.word b))

/-- A geometric evaluation of the marked words on O can be given in the
bank presentation. The original signed stacks then have the required two
attachments, before any change of base (X 8096–8123). -/
def horizontalPage
    (attach : (Fin 11 → ℤ × ℤ) → ZerothHomotopy (Circle × Displacement K.cutY) →
      (S.eval.capNeg.obj S.eval.face.vacObj).H)
    (coreAttachment : r.onPage true = attach (banks cores) (.mk (1, liftReading K.cutY cores)))
    (slotAttachment : r.onPage false =
      attach (banks negCollars) (.mk (-1, liftReading K.cutY negCollars)))
    (base : DGFunctor S.eval.face.C M.Rf) (point : base.obj S.eval.face.vacObj = M.ptf)
    (pageMap : S.eval.capNeg.Hom (base.restrictLeft M.Kf))
    (empty : atPoint (fun b => (M.Kf.obj b).H) point ((pageMap.app _).mapH
      ((S.eval.capNeg.obj _).cls S.eval.emptyNeg S.eval.emptyNeg_closed)) = vacuum M)
    (core : ∀ i, endMap base point (((c.cores i).map DiskCut.ordinary).sum.2) =
      (c.sheets false).core i)
    (slot : ∀ e, endMap base point (((c.slots e).map DiskCut.ordinary).sum.2) =
      (c.sheets false).slot e) : HorizontalPage c where
  attach := attach
  numerator := (congrArg (onEmpty (S := S)) (r.read_word true)).symm.trans coreAttachment
  denominator := (congrArg (onEmpty (S := S)) (r.read_word false)).symm.trans slotAttachment
  base := base
  point := point
  pageMap := pageMap
  empty := empty
  core i := (congrArg (fun x => endMap base point (Prod.snd x))
    (DiskCut.sum_signed (c.cores i))).trans ((core i).trans
      (congrArg (fun sh : Sheets M => sh.core i) c.signed_eq.symm))
  slot e := (congrArg (fun x => endMap base point (Prod.snd x))
    (DiskCut.sum_signed (c.slots e))).trans ((slot e).trans
      (congrArg (fun sh : Sheets M => sh.slot e) c.signed_eq.symm))

end BankSheetReading
end ExoticS4.SeamVolume
