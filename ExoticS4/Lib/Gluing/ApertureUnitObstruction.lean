module

public import ExoticS4.Lib.Gluing.ApertureLiftSewing
public import ExoticS4.Lib.Gluing.MovingCollarCutLevels

/-!
# Zero-length units of aperture substitution

The geometric exterior model with embedded cores and marked ends can describe
positive-length collars. At an unchanged input, the incoming and outgoing
marks at each signed point coincide in the physical aperture. F 326–338
adjoins length zero to the operation space for this case.
-/

public noncomputable section

open CategoryTheory Manifold
open scoped ContDiff Manifold Simplicial Topology unitInterval

namespace ExoticS4.Annular

variable {H M K N V : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {IM : ModelWithCorners ℝ ℝ H} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : ModelWithCorners ℝ V K} [IsManifold J 1 N] {ι : Type}
  {source : SourceCollars IM M ι} {target : TargetCollars J N ι} {region banks : Set N}

/-- Distinct end labels of a geometric exterior give distinct points of the
physical tangle. Agreement on the collar germ includes agreement at its
endpoint (F 313–324). -/
theorem FramedExterior.injective_endpoints (f : FramedExterior source target region banks) :
    Function.Injective (fun i => target.ray i 0) := by
  obtain ⟨_, h⟩ := f.property.2.2.2
  intro i j hij
  apply source.endpoint.injective
  apply Subtype.ext
  apply f.property.1.1.isEmbedding.injective
  simpa only [source.ray_zero] using
    ((h i).self_of_nhds.choose.symm.trans (hij.trans (h j).self_of_nhds.choose))

/-- Two coincident prescribed ends obstruct even a single geometric arrow
with those markings (F 317–324, 326–338). -/
theorem isEmpty_geometricFramedExterior_of_coincident_endpoints {i j : ι} (hne : i ≠ j)
    (h : target.ray i 0 = target.ray j 0) :
    IsEmpty (GeometricFramedExterior source target region banks) :=
  ⟨fun e => Quot.inductionOn e fun f => hne (FramedExterior.injective_endpoints f h)⟩

variable {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
  {t : CutTangle cut T}

/-- The length-zero collar at any nonempty signed aperture cannot be a
geometric exterior with separate incoming and outgoing ends. Both marks
would be the point identified by the two-piece overlap in
`Aperture.spherePoint_agrees`. This applies in any ambient coordinates
(F 326–338, 943–947). -/
theorem isEmpty_geometricFramedExterior_of_aperture_unit
    (a : CutTangle.Aperture o t) (u : Fin (2 * a.pairs)) (coordinates : cut.Face → N)
    {i j : ι} (hne : i ≠ j)
    (hin : target.ray i 0 = coordinates (a.pieceInclusion true
      (CutTangle.Aperture.spherePoint (a.ends u))))
    (hout : target.ray j 0 = coordinates (a.shell ⟨1 / 2, by norm_num⟩ (a.ends u))) :
    IsEmpty (GeometricFramedExterior source target region banks) :=
  isEmpty_geometricFramedExterior_of_coincident_endpoints hne
    (hin.trans ((congrArg coordinates (a.spherePoint_agrees (a.ends u))).trans hout.symm))

end ExoticS4.Annular

namespace ExoticS4.CutTangle.Aperture

variable {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
  {t : CutTangle cut T}

/-- The unchanged physical aperture does not have strict clearance inside
itself. Even for the empty end configuration its radius-one-half sphere
obstructs treating the identity as a proper substitution (F 326–338). -/
theorem closedInput_not_subset_own_openInput (a : Aperture o t) :
    ¬ a.closedInput ⊆ a.openInput := by
  let u : Direction := ⟨PiLp.single 2 (1 : Fin 4) (1 : ℝ),
    by simp, by simp [PiLp.norm_single]⟩
  let z := spherePoint u
  have hm : (a.pieceInclusion true z).val ∈ a.closedInput :=
    ⟨z.val, z.property, by
      rw [a.spherePoint_agrees u, a.shell_eq]
      norm_num [z, spherePoint]⟩
  have hr := (a.spherePoint_agrees u).symm ▸ a.shell_middle_mem_retained u
  intro h
  obtain ⟨w, hw, he⟩ := h hm
  exact hr a.toInputChart (by simp) ⟨w, hw.1, hw.2.le⟩ hw.2 (Subtype.ext he)

end ExoticS4.CutTangle.Aperture

namespace ExoticS4.FaceExteriorSubstitution

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  {T : ThomModel} {C : DGCat k} {obj : CutTangle cut T → C.Obj}
  (S : FaceExteriorSubstitution o cut T C obj) {t : CutTangle cut T}

/-- The identity of the singleton aperture maps to the actual degenerate
exterior arrow. Its two faces have the same physical ball parametrization,
the one used for sewing the integral lift (F 326–338, 354–370, 943–947). -/
theorem opened_singleton_identity_charts (a : CutTangle.Aperture o t) :
    let b := CutTangle.Apertures.singleton a
    let opening := S.opened t ≫ Limits.pullback.fst _ _
    let e := opening.app (Opposite.op ⦋0⦌) (nerveEquiv.symm b)
    let arrow := (nerve.edgeMk (𝟙 b)).map opening
    arrow = SSet.Edge.id e ∧
      (S.charts (S.diagram.exteriors.δ 1 arrow.edge)).map CutTangle.InputChart.point =
        [a.toInputChart.point] ∧
      (S.charts (S.diagram.exteriors.δ 0 arrow.edge)).map CutTangle.InputChart.point =
        [a.toInputChart.point] := by
  dsimp only
  constructor
  · rw [nerve.edgeMk_id]
    exact SSet.Edge.map_id _ _
  · rw [SSet.Edge.src_eq, SSet.Edge.tgt_eq]
    have h :
        (S.charts ((S.opened t ≫ Limits.pullback.fst _ _).app (Opposite.op ⦋0⦌)
          (nerveEquiv.symm (CutTangle.Apertures.singleton a)))).map CutTangle.InputChart.point =
            [a.toInputChart.point] := by
      simpa [CutTangle.Apertures.singleton, List.ofFn_succ] using
        S.opened_charts t (CutTangle.Apertures.singleton a)
    exact ⟨h, h⟩

end ExoticS4.FaceExteriorSubstitution
