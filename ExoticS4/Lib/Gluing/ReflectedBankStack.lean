module

public import ExoticS4.Lib.Gluing.CollarTransport

/-!
# Reflection of a marked collar stack

Reflecting a subdivided strip exchanges its two appending charts. The
comparison keeps the defining germ and the entire Thom path in the frame
of the supplied reading (F l.692–713, 1515–1545, X l.3613–3619).
-/

@[expose] public noncomputable section

namespace ExoticS4.Cut.Seam.ProductCollar

open Set

variable {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam} {C : S.ProductCollar}

/-- Restricting a marked reading twice composes the two placement maps
(F l.692–713, 943–965). -/
theorem Reads.trans {T : ThomModel} {Y W Z : Type}
    [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace Z]
    {A : SurfaceData Y} {B : SurfaceData W} {D : SurfaceData Z}
    {f : C(W, Y)} {g : C(Z, W)}
    {L : FramedLift T A} {M : FramedLift T B} {N : FramedLift T D}
    (h : Reads f L M) (j : Reads g M N) : Reads (f.comp g) L N :=
  ⟨(congrArg (fun s : SurfaceData W => s.pullback g) h.surface_eq).trans j.surface_eq,
    fun x => (h.collapse_eq (g x)).trans (j.collapse_eq x),
    fun s x => (h.path_eq s (g x)).trans (j.path_eq s x)⟩

private theorem reverseBand_depth (C : S.ProductCollar)
    (z : S.carrier × Icc (-C.width) C.width) :
    ((C.reverseBand z).2 : ℝ) = -(z.2 : ℝ) := by
  change (C.depthParam (unitInterval.symm (C.depthParam.symm z.2)) : ℝ) = _
  simp only [depthParam, Homeomorph.symm_symm, iccHomeoI_symm_apply_coe, iccHomeoI_apply_coe,
    unitInterval.symm]
  field_simp [ne_of_gt C.width_pos]
  ring

private theorem reverseBand_half (C : S.ProductCollar) (side : Cut.Side) :
    C.reverseBand.comp (C.halfBand side) =
      (C.halfBand (match side with | .neg => .pos | .pos => .neg)).comp C.reverseBand := by
  refine ContinuousMap.ext fun z => Prod.ext rfl (Subtype.ext ?_)
  cases side <;>
    simp only [ContinuousMap.comp_apply, reverseBand_depth, halfBand, halfDepth,
      ContinuousMap.coe_mk, endDepth] <;> ring

/-- Reversing a foot chart exchanges its marked boundary inclusions
(F l.1515–1545). -/
theorem reverseBand_end (C : S.ProductCollar) (side : Cut.Side) :
    C.reverseBand.comp (C.endInBand side) =
      C.endInBand (match side with | .neg => .pos | .pos => .neg) := by
  refine ContinuousMap.ext fun _ => Prod.ext rfl (Subtype.ext ?_)
  cases side <;> simp only [ContinuousMap.comp_apply, reverseBand_depth, endInBand,
    ContinuousMap.coe_mk, endDepth, neg_neg]

/-- Once the reflected germ extends regularly in the foot chart, its
lift is obtained by pulling back the collapse and the full nullhomotopy.
Both reflected ends retain the prescribed endpoint lifts
(F l.943–965, 1515–1545, X l.3613–3619). -/
def BandTangle.reflect {T : ThomModel} {p q : S.LiftedEndpoints T} (a : C.BandTangle p q)
    (regular : C.BandRegular (a.surface.pullback C.reverseBand)) : C.BandTangle q p where
  surface := a.surface.pullback C.reverseBand
  regular := regular
  lift := a.lift.pullback C.reverseBand
  germ_neg := (congrArg (fun f : C(_, _) => a.surface.pullback f)
    (reverseBand_end C .neg)).trans a.germ_pos
  germ_pos := (congrArg (fun f : C(_, _) => a.surface.pullback f)
    (reverseBand_end C .pos)).trans a.germ_neg
  collapse_neg z := (congrArg a.lift.collapse
    (DFunLike.congr_fun (reverseBand_end C .neg) z)).trans (a.collapse_pos z)
  collapse_pos z := (congrArg a.lift.collapse
    (DFunLike.congr_fun (reverseBand_end C .pos) z)).trans (a.collapse_neg z)
  path_neg t z := (congrArg (fun x => a.lift.path (t, x))
    (DFunLike.congr_fun (reverseBand_end C .neg) z)).trans (a.path_pos t z)
  path_pos t z := (congrArg (fun x => a.lift.path (t, x))
    (DFunLike.congr_fun (reverseBand_end C .pos) z)).trans (a.path_neg t z)

/-- The reflected chart reads the original germ and lift at every point
of the strip (F l.943–965, 1515–1545). -/
theorem BandTangle.read_reflect {T : ThomModel} {p q : S.LiftedEndpoints T}
    (a : C.BandTangle p q) (regular : C.BandRegular (a.surface.pullback C.reverseBand)) :
    Reads C.reverseBand a.lift (a.reflect regular).lift :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A reflected stack is read on its two halves in the opposite order.
Each equality compares the carrier, ordered defining function, collapse
and full lift through the same appending chart (F l.692–713, 1515–1545).
The reflected bands here use the frame in which their defining germs are
pulled back along the reflected chart. -/
theorem Stacks.reflected {T : ThomModel} {p q r : S.LiftedEndpoints T}
    {a : C.BandTangle p q} {b : C.BandTangle q r} {ab : C.BandTangle p r}
    {ar : C.BandTangle q p} {br : C.BandTangle r q} {abr : C.BandTangle r p}
    (h : C.Stacks a b ab)
    (ha : Reads C.reverseBand a.lift ar.lift)
    (hb : Reads C.reverseBand b.lift br.lift)
    (hab : Reads C.reverseBand ab.lift abr.lift) : C.Stacks br ar abr := by
  refine ⟨?_, ?_⟩
  · have read : Reads (C.reverseBand.comp (C.halfBand .neg)) ab.lift br.lift :=
      (reverseBand_half C .neg).symm ▸ h.later.trans hb
    exact ⟨(congrArg (fun s : SurfaceData _ => s.pullback (C.halfBand .neg))
      hab.surface_eq).symm.trans read.surface_eq,
      fun z => (hab.collapse_eq (C.halfBand .neg z)).symm.trans (read.collapse_eq z),
      fun s z => (hab.path_eq s (C.halfBand .neg z)).symm.trans (read.path_eq s z)⟩
  · have read : Reads (C.reverseBand.comp (C.halfBand .pos)) ab.lift ar.lift :=
      (reverseBand_half C .pos).symm ▸ h.earlier.trans ha
    exact ⟨(congrArg (fun s : SurfaceData _ => s.pullback (C.halfBand .pos))
      hab.surface_eq).symm.trans read.surface_eq,
      fun z => (hab.collapse_eq (C.halfBand .pos z)).symm.trans (read.collapse_eq z),
      fun s z => (hab.path_eq s (C.halfBand .pos z)).symm.trans (read.path_eq s z)⟩

end ExoticS4.Cut.Seam.ProductCollar
