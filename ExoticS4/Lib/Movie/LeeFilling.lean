module

public import ExoticS4.Lib.Movie.PuncturedSurface
public import ExoticS4.Lib.Lasagna.Ball
public import ExoticS4.Lib.Lasagna.Compress
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Orientations of a collared Lee filling

An orientation in Ren–Willis Proposition 2.8(5) is a choice, on each
connected component, of agreement with the given orientation. The restrictions
to the input links and to the link at infinity use the actual ball charts and
conical end of the filling (F l.1294–1306).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Set Metric Filter
open scoped Manifold Topology

variable {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L)

/-- Components on which the orientation of a framed link may be reversed
(Ren–Willis Prop. 2.8, HTML l.405–421). -/
abbrev LinkComponent (L : FramedLink) := ConnectedComponents (linkSupport L)

/-- Components of the punctured surface, including any closed components. -/
abbrev Sheet := ConnectedComponents F.surface.carrier

/-- The inward boundary incidence in the specified chart (F l.199–209).
Its domain uses the given input link with its cone germ. -/
def inputPoint (i : Fin F.n) (z : linkSupport (F.link i)) : F.surface.carrier :=
  ⟨F.chart i z, (((subset_of_mem_nhdsSet (F.collar i)) z.property.2).2
    (mem_sphere_zero_iff_norm.mp z.property.2).ge).mpr z.property.1⟩

theorem continuous_inputPoint (i : Fin F.n) : Continuous (inputPoint F i) :=
  Continuous.subtype_mk ((F.isBallChart i).continuousOn.comp_continuous continuous_subtypeVal
    fun z => sphere_subset_closedBall z.property.2) _

/-- Restriction of component orientations to input sphere `i`. -/
def inputSheet (i : Fin F.n) : LinkComponent (F.link i) → Sheet F :=
  (continuous_inputPoint F i).connectedComponentsMap

/-- A positive cutoff in the conical end. Every ball filling admits one. -/
structure EndRadius where
  /-- The cutoff radius. -/
  radius : ℝ
  pos : 0 < radius
  cone : ∀ y : E4, radius ≤ ‖y‖ → (y ∈ F.surface.carrier ↔ y ∈ L.cone)

/-- Obtain a conical cutoff from the compact support of the perturbation. -/
def endRadius : EndRadius F :=
  let r := F.exists_radius.choose
  let hr := F.exists_radius.choose_spec
  ⟨r, hr.1, fun y hy => (hr.2.2 y hy).2⟩

private theorem locallyConnected : LocallyConnectedSpace F.surface.carrier :=
  letI := (exists_fillingSurfaceAtlas F).choose
  ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) F.surface.carrier

namespace EndRadius

variable {F} (e : EndRadius F)

/-- The whole outgoing ray lies on the traced sheet beyond the cutoff. -/
def ray (z : linkSupport L) (t : Ici e.radius) : F.surface.carrier :=
  have hn : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property.2
  have ht : ‖t.val • z.val‖ = t.val := by
    rw [norm_smul, Real.norm_of_nonneg (e.pos.le.trans t.property), hn, mul_one]
  ⟨t.val • z.val, (e.cone _ (ht.symm ▸ t.property)).mpr
    ((L.smul_mem_cone _ (e.pos.trans_le t.property) _).mpr z.property.1)⟩

/-- Incidence of the actual outgoing link at the chosen radius. -/
def point (z : linkSupport L) : F.surface.carrier := e.ray z ⟨e.radius, le_rfl⟩

theorem continuous_point : Continuous e.point :=
  Continuous.subtype_mk ((continuous_const (y := e.radius)).smul continuous_subtypeVal) _

/-- The output components read in the given conical end. -/
def outputSheet : LinkComponent L → Sheet F := e.continuous_point.connectedComponentsMap

/-- Changing the radius along an outgoing ray stays on the same sheet. -/
theorem ray_component (z : linkSupport L) (t : Ici e.radius) :
    ConnectedComponents.mk (e.point z) = ConnectedComponents.mk (e.ray z t) := by
  let := locallyConnected F
  let : PreconnectedSpace (Ici e.radius) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have hcont : Continuous (e.ray z) :=
    Continuous.subtype_mk (continuous_subtypeVal.smul continuous_const) _
  exact (ConnectedComponents.continuous_coe.comp hcont).isConst_of_preconnectedSpace _ t

/-- Comparing both readings on a common outer sphere proves that the
outgoing incidence is independent of the cutoff (F l.1294–1303). -/
theorem outputSheet_eq (e' : EndRadius F) : e.outputSheet = e'.outputSheet := by
  funext c
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  exact (e.ray_component z ⟨max e.radius e'.radius, le_max_left _ _⟩).trans
    (e'.ray_component z ⟨max e.radius e'.radius, le_max_right _ _⟩).symm

end EndRadius

/-- The punctured surface has finitely many components. Its compact part
meets every component since every point at infinity can be brought inward
on its conical ray (F l.199–209, 1294–1303). -/
theorem finite_sheet : Finite (Sheet F) := by
  let := locallyConnected F
  let e := endRadius F
  let K := (Subtype.val : F.surface.carrier → E4) ⁻¹' closedBall 0 e.radius
  have hK : IsCompact K :=
    F.isFramedSurface.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_closedBall _ _)
  apply Finite.of_finite_univ
  apply ((hK.image ConnectedComponents.continuous_coe).finite_of_discrete).subset
  intro c _
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  by_cases hx : ‖x.val‖ ≤ e.radius
  · exact ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩
  · have hr := (not_le.mp hx).le
    have hpos := e.pos.trans_le hr
    have hc := (e.cone x.val hr).mp x.property
    let z : linkSupport L := ⟨‖x.val‖⁻¹ • x.val,
      (L.smul_mem_cone _ (inv_pos.mpr hpos) _).mpr hc,
      mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, hpos.ne'])⟩
    have hp : e.point z ∈ K := by
      apply mem_closedBall_zero_iff.mpr
      change ‖e.radius • z.val‖ ≤ e.radius
      rw [norm_smul, Real.norm_of_nonneg e.pos.le, mem_sphere_zero_iff_norm.mp z.property.2,
        mul_one]
    have hback : e.ray z ⟨‖x.val‖, hr⟩ = x :=
      Subtype.ext (by change ‖x.val‖ • (‖x.val‖⁻¹ • x.val) = x.val; simp [smul_smul, hpos.ne'])
    exact ⟨e.point z, hp, (e.ray_component z ⟨‖x.val‖, hr⟩).trans (congrArg _ hback)⟩

end ExoticS4.Movie.LeeFilling
