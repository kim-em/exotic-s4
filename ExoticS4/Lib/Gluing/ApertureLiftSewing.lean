module

public import ExoticS4.Lib.Annular.MeridionalLiftChains
public import ExoticS4.Lib.Gluing.ExteriorSubstitution

/-!
# Sewing the integral lift at one aperture

For the substitution filling a single aperture in a fixed lifted tangle,
the physical pieces are the actual retained complement and the closed input
ball. Their intersection consists of the points on the marked input sphere.
Restriction and sewing identify the spaces of lifts with the normal equation
held fixed (F 313–324, 354–368, 943–947).
-/

public noncomputable section

namespace ExoticS4.CutTangle.Aperture

open CategoryTheory Filter Manifold Metric Set
open scoped ContDiff ExoticS4.FramedLift Manifold Topology unitInterval

variable {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
  {t : CutTangle cut T} (a : Aperture o t)

private theorem chart_mem_unitBall {v : E4} (h : ‖v‖ ≤ 1 / 2) :
    v ∈ closedBall (0 : E4) 1 := by
  simpa only [mem_closedBall, dist_zero_right] using h.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)

private theorem chart_injOn : InjOn a.chart (closedBall (0 : E4) 1) :=
  let ⟨_, _, hU, hinj, _⟩ := a.oriented
  hinj.mono hU

private theorem mem_retained_iff (p : cut.Face) :
    p ∈ retained [a.toInputChart] ↔ p.val ∉ a.openInput := by
  constructor
  · rintro h ⟨z, hz, hp⟩
    exact h a.toInputChart (by simp) ⟨z, hz.1, hz.2.le⟩ hz.2 (Subtype.ext hp)
  · intro h c hc z hz hp
    obtain rfl : c = a.toInputChart := List.mem_singleton.mp hc
    exact h ⟨z.val, ⟨z.property.1, hz⟩, congrArg Subtype.val hp⟩

/-- The actual open aperture is open relative to the cutting face (F 313–324). -/
theorem isOpen_openInput_preimage :
    IsOpen ((Subtype.val : cut.Face → X) ⁻¹' a.openInput) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨z, hz, hp⟩
  obtain ⟨U, _, hU, _, hloc⟩ := a.oriented
  have h := (hloc z (hU (chart_mem_unitBall hz.2.le))).1
  have hzInv : h.localInverse p.val = z :=
    hp ▸ h.localInverse_left_inv h.localInverse_mem_target
  have hn : ContinuousAt (fun q : cut.Face => ‖h.localInverse q.val‖) p :=
    (continuous_norm.continuousAt.comp (hp ▸ h.continuousAt_localInverse)).comp
      continuous_subtypeVal.continuousAt
  have hsmall : ∀ᶠ q : cut.Face in 𝓝 p, ‖h.localInverse q.val‖ < 1 / 2 :=
    hn.eventually_lt continuousAt_const (by simpa only [hzInv] using hz.2)
  have hsource : ∀ᶠ q : cut.Face in 𝓝 p, q.val ∈ h.localInverse.source :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (h.localInverse_open_source.mem_nhds (hp ▸ h.localInverse_mem_source))
  filter_upwards [hsmall, hsource] with q hq hqs
  have heq := h.localInverse_right_inv hqs
  have hh := a.height (h.localInverse q.val) (chart_mem_unitBall hq.le)
  exact ⟨_, ⟨hh.symm.trans ((congrArg cut.f heq).trans q.property), hq⟩, heq⟩

private instance : CompactSpace cut.Face :=
  isCompact_iff_compactSpace.mp (isClosed_singleton.preimage cut.smooth.continuous).isCompact

private instance : CompactSpace (retained [a.toInputChart]) :=
  have he : retained [a.toInputChart] = ((Subtype.val : cut.Face → X) ⁻¹' a.openInput)ᶜ :=
    Set.ext (mem_retained_iff a)
  isCompact_iff_compactSpace.mp (he.symm ▸ a.isOpen_openInput_preimage.isClosed_compl.isCompact)

local instance : CompactSpace InputPoint := by
  change CompactSpace ({v : E4 | v 0 = 0 ∧ ‖v‖ ≤ 1 / 2} : Set E4)
  apply isCompact_iff_compactSpace.mp
  have he : Continuous (fun v : E4 => v 0) := (EuclideanSpace.proj (0 : Fin 4)).continuous
  have hb : IsClosed {v : E4 | ‖v‖ ≤ (1 : ℝ) / 2} := isClosed_le continuous_norm continuous_const
  have hh : IsClosed {v : E4 | v 0 = 0} := isClosed_singleton.preimage he
  refine (isCompact_closedBall (0 : E4) (1 / 2)).of_isClosed_subset (hh.inter hb) ?_
  exact fun v (h : v 0 = 0 ∧ ‖v‖ ≤ 1 / 2) => by
    simpa only [mem_closedBall, dist_zero_right] using h.2

/-- `false` is the retained exterior and `true` is the filling ball of the
single substitution (F 313–324, 354–368). -/
@[expose] def Piece : Bool → Type
  | false => retained [a.toInputChart]
  | true => InputPoint

instance : (b : Bool) → TopologicalSpace (a.Piece b)
  | false => inferInstanceAs (TopologicalSpace (retained [a.toInputChart]))
  | true => inferInstanceAs (TopologicalSpace InputPoint)

instance : (b : Bool) → CompactSpace (a.Piece b)
  | false => inferInstanceAs (CompactSpace (retained [a.toInputChart]))
  | true => inferInstanceAs (CompactSpace InputPoint)

private theorem continuous_point : Continuous a.toInputChart.point := by
  have h : ContinuousOn a.chart {v : E4 | v 0 = 0 ∧ ‖v‖ ≤ 1 / 2} :=
    a.oriented.continuousOn.mono (fun v (hv : v 0 = 0 ∧ ‖v‖ ≤ 1 / 2) =>
      chart_mem_unitBall hv.2)
  exact (continuousOn_iff_continuous_domRestrict.mp h).subtype_mk _

/-- Both inclusions use the physical points in the same cutting face
(F 313–324, 354–368). -/
def pieceInclusion : (b : Bool) → C(a.Piece b, cut.Face)
  | false => ⟨Subtype.val, continuous_subtypeVal⟩
  | true => ⟨a.toInputChart.point, continuous_point a⟩

/-- The exterior piece uses the inclusion of the retained subset (F 313–324). -/
@[simp] theorem pieceInclusion_false (p : a.Piece false) : a.pieceInclusion false p = p.val := by
  simp only [pieceInclusion]
  rfl

private theorem piece_cover (p : cut.Face) : ∃ b z, a.pieceInclusion b z = p := by
  by_cases hp : p ∈ retained [a.toInputChart]
  · exact ⟨false, ⟨p, hp⟩, rfl⟩
  · obtain ⟨z, hz, h⟩ := not_not.mp (fun hn => hp ((mem_retained_iff a p).mpr hn))
    exact ⟨true, ⟨z, hz.1, hz.2.le⟩, Subtype.ext h⟩

/-- The retained exterior meets the filling ball at radius one half
(F 313–324, 943–947). -/
theorem piece_overlap (z : InputPoint) :
    a.pieceInclusion true z ∈ retained [a.toInputChart] ↔ ‖z.val‖ = 1 / 2 := by
  rw [mem_retained_iff]
  constructor
  · intro h
    exact z.property.2.antisymm (le_of_not_gt (fun hz => h ⟨z, ⟨z.property.1, hz⟩, rfl⟩))
  · rintro hz ⟨w, hw, heq⟩
    have he := a.chart_injOn (chart_mem_unitBall hw.2.le) (chart_mem_unitBall z.property.2) heq
    exact hw.2.not_ge (he.symm ▸ hz.ge)

/-- The boundary point with the given marked direction (F 313–324). -/
@[expose] def spherePoint (u : Direction) : InputPoint :=
  ⟨(1 / 2 : ℝ) • u.val, by simp [u.property.1], by
    rw [norm_smul, u.property.2, mul_one, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]⟩

/-- The overlap of the two pieces identifies the original product-collar
directions on the physical input sphere (F 313–324, 943–947). -/
theorem spherePoint_agrees (u : Direction) :
    a.pieceInclusion true (spherePoint u) = a.shell ⟨1 / 2, by norm_num⟩ u := by
  apply Subtype.ext
  rw [a.shell_eq]
  change a.chart ((1 / 2 : ℝ) • u.val) = a.chart (((1 + 1 / 2) / 3 : ℝ) • u.val)
  norm_num

/-- This sphere belongs to the retained exterior as well as the filling ball
(F 313–324, 943–947). -/
theorem shell_middle_mem_retained (u : Direction) :
    a.shell ⟨1 / 2, by norm_num⟩ u ∈ retained [a.toInputChart] := by
  rw [← a.spherePoint_agrees u, a.piece_overlap]
  change ‖(1 / 2 : ℝ) • u.val‖ = 1 / 2
  rw [norm_smul, u.property.2, mul_one, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]

/-- Over this aperture the integral lifts on the two pieces must agree at
each common point and for the entire Thom path (F 943–947). -/
abbrev MatchingLifts := Annular.MeridionalCut.CoverLifts T t.surface a.pieceInclusion

/-- Restrict the full space of lifts to the actual two pieces of the substitution.
The inverse sews their paths, including every interior path time (F 943–947). -/
def liftSewing : FramedLift T t.surface ≃ₜ a.MatchingLifts :=
  Annular.MeridionalCut.coverLiftHomeomorph T t.surface a.pieceInclusion (piece_cover a)

/-- At both ends of the substitution the inverse recovers the specified
lift on the corresponding physical piece (F 354–368, 943–947). -/
theorem liftSewing_symm_restrict (L : a.MatchingLifts) (b : Bool) :
    (a.liftSewing.symm L).pullback (a.pieceInclusion b) = L.val b :=
  Annular.MeridionalCut.coverLiftHomeomorph_symm_restrict T t.surface a.pieceInclusion
    (piece_cover a) L b

/-- The marking in each piece is restriction through its physical inclusion
(F 354–368, 943–947). -/
theorem liftSewing_apply (L : FramedLift T t.surface) (b : Bool) :
    (a.liftSewing L).val b = L.pullback (a.pieceInclusion b) := by
  simpa only [Homeomorph.symm_apply_apply] using
    (a.liftSewing_symm_restrict (a.liftSewing L) b).symm

/-- The marked lift space of one filled aperture and the matched local lifts
have isomorphic singular simplicial sets (F 301–306, 943–947). -/
def singularLiftSewing :
    TopCat.toSSet.obj (TopCat.of (FramedLift T t.surface)) ≅
      TopCat.toSSet.obj (TopCat.of a.MatchingLifts) :=
  TopCat.toSSet.mapIso (TopCat.isoOfHomeo a.liftSewing)

end ExoticS4.CutTangle.Aperture

namespace ExoticS4.CutTangle.Apertures

/-- The single-input configuration for the substitution `empty ≤ singleton a`
(F 313–324, 354–370). -/
@[expose] def singleton {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
    {t : CutTangle cut T} (a : Aperture o t) : Apertures o t :=
  ⟨1, fun _ => a, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩

end ExoticS4.CutTangle.Apertures

namespace ExoticS4.FaceExteriorSubstitution

open CategoryTheory Set
open scoped Simplicial

private theorem retained_eq_of_point_eq {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    {cs ds : List (CutTangle.InputChart o cut)}
    (h : cs.map CutTangle.InputChart.point = ds.map CutTangle.InputChart.point) :
    CutTangle.retained cs = CutTangle.retained ds := by
  ext p
  have hp (bs : List (CutTangle.InputChart o cut)) : p ∈ CutTangle.retained bs ↔
      ∀ f ∈ bs.map CutTangle.InputChart.point, ∀ z : CutTangle.InputPoint,
        ‖z.val‖ < 1 / 2 → f z ≠ p := by
    constructor
    · intro ht f hf
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
      exact ht c hc
    · exact fun ht c hc => ht c.point (List.mem_map_of_mem hc)
  rw [hp cs, hp ds, h]

/-- At the one-input end of the filling substitution the mark is the exterior
restriction in the sewing isomorphism, including the full Thom path
(F 354–368, 943–947). -/
theorem opened_singleton_lift {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {C : DGCat k} {obj : CutTangle cut T → C.Obj}
    (S : FaceExteriorSubstitution o cut T C obj) {t : CutTangle cut T}
    (a : CutTangle.Aperture o t) :
    let e := (S.opened t ≫ Limits.pullback.fst _ _).app (Opposite.op ⦋0⦌)
      (nerveEquiv.symm (CutTangle.Apertures.singleton a))
    ∃ identify : CutTangle.retained (S.charts e) ≃ a.Piece false,
      ∀ p, (identify p).val = p.val ∧
        (S.sheet e).f p = (t.surface.pullback (a.pieceInclusion false)).f (identify p) ∧
        (S.lift e).collapse p = ((a.liftSewing t.lift).val false).collapse (identify p) ∧
        ∀ v, (S.lift e).path (v, p) = ((a.liftSewing t.lift).val false).path (v, identify p) := by
  let b := CutTangle.Apertures.singleton a
  let e := (S.opened t ≫ Limits.pullback.fst _ _).app (Opposite.op ⦋0⦌) (nerveEquiv.symm b)
  have hc : (S.charts e).map CutTangle.InputChart.point = [a.toInputChart.point] := by
    simpa [e, b, CutTangle.Apertures.singleton, List.ofFn_succ] using S.opened_charts t b
  have hret : CutTangle.retained (S.charts e) = CutTangle.retained [a.toInputChart] :=
    retained_eq_of_point_eq (by simpa only [List.map_singleton] using hc)
  let identify : CutTangle.retained (S.charts e) ≃ a.Piece false :=
    { toFun := fun p => ⟨p.val, hret ▸ p.property⟩
      invFun := fun p => ⟨p.val, hret.symm ▸ p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨identify, fun p => ⟨rfl, ?_⟩⟩
  rw [a.liftSewing_apply]
  obtain ⟨hf, hc, hp⟩ := S.opened_lift t b p
  have hval : (identify p).val = p.val := rfl
  have hpoint : a.pieceInclusion false (identify p) = p.val :=
    (a.pieceInclusion_false (identify p)).trans hval
  change (S.sheet e).f p = t.surface.f (a.pieceInclusion false (identify p)) ∧
    (S.lift e).collapse p = t.lift.collapse (a.pieceInclusion false (identify p)) ∧
    ∀ v, (S.lift e).path (v, p) = t.lift.path (v, a.pieceInclusion false (identify p))
  rw [hpoint]
  exact ⟨hf, hc, hp⟩

end ExoticS4.FaceExteriorSubstitution
