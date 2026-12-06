module

public import ExoticS4.Paper.SeamCylinderCuts

/-!
# Constructing the signed detection modules

X 6498–6523, 8096–8127, 8169–8173. Before either sign is known, the sector
data specify the projected volume on the algebras. The inputs below concern
local cuts, the unlocalized page, and the pointed module comparison. They
construct the scalar sector, the page vacuum boundary, and the cap operation
in the existing C10 and C11 constructors.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.SeamVolume

open DGCat

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
  {S : VacuumSewing G K pin} {D : PolygonSectorData S}

/-- Local geometric markings with the common volume fixed once. Ordinary
readings belong to the same horizontal cuts used by the signed action.
The algebraic sector cycles are specified prior to the two module tests
(X 6498–6523, 8096–8127). -/
structure CylinderMarking (D : PolygonSectorData S) where
  /-- Horizontal disks of the eight cores and eleven slots (X 6498–6507, 8096–8106). -/
  cuts : SheetCuts D.toPolygonData
  /-- Ordinary squared-trace readings on the handle faces, cable ends and slots. -/
  ordinary : PolygonPlacement (cuts.sheets false)
  /-- Attachment of the same disks to the original page and its marked vacuum. -/
  page : HorizontalPage cuts
  volume_eq : D.volumeClass D.ptf =
    mulAt (M := D.toPolygonData) ordinary.inverse (cuts.sheets false).num

namespace CylinderMarking

variable (g : CylinderMarking D)

/-- The actual disk movies in the assembled modules use the specified
ordinary handle, cable and slot readings (X 6498–6523, 8126–8127). -/
def placement : Placement (g.cuts.sheets true) :=
  g.page.cut.placement (g.cuts.signed_eq.symm ▸ g.ordinary)

private theorem volume_eq_signed : D.volumeClass D.ptf = g.placement.volume := by
  have eqPlacement {a b : Sheets D.toPolygonData} (h : a = b) (p : PolygonPlacement b)
      (c : PageCylinderCut a) :
      (c.placement (h.symm ▸ p)).volume = mulAt (M := D.toPolygonData) p.inverse b.num := by
    cases h
    rfl
  exact g.volume_eq.trans (eqPlacement g.cuts.signed_eq g.ordinary g.page.cut).symm

include g

/-- The designated volume of the assembled sector algebras acts by +1 on
both the polygon scalar copy and the page vacuum (X 6522–6523, 8126–8127).
Neither module sign is an input. -/
theorem sign (a : D.toPolygonData.Af) :
    rightAct (M := D.toPolygonData) (D.toPolygonData.scal a) (D.volumeClass D.ptf) =
      D.toPolygonData.scal a ∧
    leftAct (M := D.toPolygonData) (D.volumeClass D.ptf) (vacuum D.toPolygonData) =
      vacuum D.toPolygonData :=
  g.volume_eq_signed ▸ g.placement.fixes_both a

/-- Vanishing of the two actual negative-sector projections of C10 and C11
(X 8126–8127). -/
theorem negative (a : D.toPolygonData.Af) :
    ((D.sectors.toRight false).app D.ptf).mapH (D.toPolygonData.scal a) = 0 ∧
      ((D.sectors.toLeft false).app D.ptf).mapH (vacuum D.toPolygonData) = 0 :=
  g.placement.negative_projections D.sectors D.volumeClass D.sectors_readsVolume
    g.volume_eq_signed a

/-- The cycle primitive needed by the page constructor, before supplying
the page estimates (X 8126–8127). -/
theorem page_boundary : ∃ v, (D.Kf.obj D.ptf).d v =
    D.Kf.actL D.ptf D.ptf (D.volume D.ptf) D.kOf - D.kOf := by
  have h := ((D.Kf.act D.ptf D.ptf).cohomologyTensor_cls
    (D.volume_closed D.ptf) D.kOf_closed).symm.trans (g.sign 1).2
  exact (Submodule.Quotient.eq _).mp h

end CylinderMarking

/-- Transport a chain map to the marked object. -/
def atHom {C : GComplex k} {ι : Type} (B : ι → GComplex k) {a b : ι}
    (h : a = b) (f : GComplex.Hom C (B a)) : GComplex.Hom C (B b) := h ▸ f

omit [CharZero k] in
private theorem atHom_mapH {C : GComplex k} {ι : Type} (B : ι → GComplex k) {a b : ι}
    (h : a = b) (f : GComplex.Hom C (B a)) (x : C.H) :
    (atHom B h f).mapH x = atPoint (fun i => (B i).H) h (f.mapH x) := by cases h; rfl

omit [CharZero k] in
/-- The transported chain map has the original value at its marked source. -/
theorem atHom_heq {C : GComplex k} {ι : Type} (B : ι → GComplex k) {a b : ι}
    (h : a = b) (f : GComplex.Hom C (B a)) (x : C.V) : HEq (f.f x) ((atHom B h f).f x) := by
  cases h
  rfl

/-- The remaining geometric inputs for the signed polygon and page. The
localization is a morphism of modules, and the empty cap is marked. The
pair, its intertwining square, both signs, and all powers are derived
(X 6498–6523, 8096–8127, 8162–8173). -/
structure GeometricModules (D : PolygonSectorData S) where
  /-- Cylinder cuts and their geometric readings on both module sides. -/
  cylinders : CylinderMarking D
  /-- Framed placement joining cap zero to the exchanged A-end slot. -/
  collar : CapSlide.Collar03 K
  /-- Exterior coefficient evaluation at both ends of the slide (X 8169–8171). -/
  pasting : CapPasting (s := cylinders.cuts.sheets true) collar
  /-- Pointed left and right maps used in the final bar comparison. -/
  caps : FinalCapMaps D.toPolygonData
  empty : capImage (cylinders.cuts.sheets true) caps.right (S.polygonCap.cls 0) =
    D.toPolygonData.scal 1

namespace GeometricModules

variable (A : GeometricModules D)

/-- The endomorphisms obtained by evaluating the signed movies. -/
abbrev sheets := A.cylinders.cuts.sheets true

/-- Localize the positive cap by the actual right module map (X 8169–8171). -/
def loc := atHom D.Nf.obj A.caps.point (A.caps.right.app S.pt)

/-- The pointed right-module comparison computes the localized cap image. -/
theorem loc_image (x : S.polygonCap.C.H) :
    A.loc.mapH (S.capToN.mapH x) = capImage A.sheets A.caps.right x :=
  atHom_mapH _ _ _ _

/-- The pointed left-module comparison sends the original vacuum to the final one. -/
theorem page_empty : atPoint (fun a => (D.Kf.obj a).H) A.caps.point
    ((A.caps.left.app S.pt).mapH ((S.Kmod.obj S.pt).cls S.kO S.kO_closed)) =
      vacuum D.toPolygonData :=
  marked_cls D.Kf.obj A.caps.point
    ((heq_of_eq A.caps.left_unit).trans (elemAt_heq D.Kf A.caps.point D.kOf))

/-- The fixed bar comparison carries every length-zero vacuum pairing to its localization. -/
theorem fin_pair (n : (S.N.obj S.pt).V) (hn : (S.N.obj S.pt).d n = 0) :
    D.fin.mapH (barClass S.N S.Kmod S.pt n S.kO hn S.kO_closed S.kO_deg) =
      (barPairWith D.Nf D.Kf D.ptf D.kOf D.kOf_closed D.kOf_deg).mapH
        (A.loc.mapH ((S.N.obj S.pt).cls n hn)) := by
  rw [A.caps.fin_eq, ← barPair_mapH₂_eq_barClass, move_pair _ _ _ A.caps.point, A.page_empty]
  exact (congrArg (fun z => (barPair D.Nf D.Kf D.ptf).mapH₂ z (vacuum D.toPolygonData))
    (atHom_mapH D.Nf.obj A.caps.point (A.caps.right.app S.pt) _).symm).trans
      (barPair_mapH₂_eq_barClass D.Nf D.Kf D.ptf (A.loc.map_closed hn) D.kOf_closed D.kOf_deg)

/-- The C10 constructor with the slot action as its actual pair operation.
The slide supplies its source square; the pointed module morphism supplies
the localized square (X 6498–6523, 8169–8173). -/
def polygon : PolygonModule S where
  toPolygonSectorData := D
  thm_10_6_positive a := (A.cylinders.negative a).1
  locN := A.loc
  fin_pair := A.fin_pair
  polygonPair := (D.Nf.act D.ptf D.ptf).mapH₂.flip (A.sheets.slot 0)
  loc_cap_pair := LinearMap.ext fun x =>
    (A.loc_image _).trans
      ((congrArg (fun z => atPoint (fun b => (D.Nf.obj b).H) A.sheets.finalPt_eq
          ((A.caps.right.app S.pt).mapH z)) (A.pasting.move x)).trans
        ((move_right D.vacuumToFinal A.caps.right A.sheets.finalPt_eq _ _).trans
          (congrArg (fun z => (D.Nf.act D.ptf D.ptf).mapH₂ z (A.sheets.slot 0))
            (A.loc_image x).symm)))
  scalar_empty := (A.loc_image _).trans A.empty
  scalar_pair a := ((D.Nf.act D.ptf D.ptf).cohomologyTensor_tmul _ _).symm.trans
    ((A.cylinders.placement.slots 0 a).trans (congrArg D.toPolygonData.scal (mul_comm _ _)))

/-- Attach the page sign boundary to the remaining page estimates. The estimates
contain no hypothesis about the sign of the volume on the vacuum (X 8126–8127). -/
def page (P : PageEstimateData A.polygon) : PageEstimate A.polygon where
  toPageEstimateData := P
  volume_fixes_kO := A.cylinders.page_boundary

/-- The same module maps give the final comparison when equipped with their
remaining base-change and omitted-seam tests (X 7962–8038, 8160–8173). -/
def finalComparison (P : PageEstimateData A.polygon) (tests : FinalSewingTests (A.page P) A.caps) :
    FinalSewingComparison (A.page P) where
  caps := A.caps
  tests := tests
  right_at_point := atHom_heq D.Nf.obj A.caps.point (A.caps.right.app S.pt)

include A

/-- On the assembled modules the cap pairs sew to the ordinary powers
against the same positive vacuum. This equation needs no page estimates,
injectivity claim, or separate assumption about the powers (X 8162–8173). -/
theorem cap_powers (j : ℕ) :
    D.fin.mapH (S.toClv (S.eval.torusClass (K.cap 0) j)) =
      (barPair D.Nf D.Kf D.ptf).mapH₂ (D.toPolygonData.scal (D.toPolygonData.t 0 ^ j))
        (vacuum D.toPolygonData) :=
  A.caps.fin_eq ▸ sewn_cap_powers A.cylinders.placement A.caps.right A.caps.left
    A.pasting.move A.empty A.page_empty j

end GeometricModules
end ExoticS4.SeamVolume
