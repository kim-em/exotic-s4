module

public import ExoticS4.Lib.Annular.FramedExterior
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Product markings on interior inputs

In this enlarged-chart presentation of F l.315–324 the input occupies the closed
half-radius ball of a labelled embedding of the unit ball. The surrounding
annulus supplies the radial product chart. Both the ray and its two transverse
vectors are pushed forward by the same map. The outer and cut charts are fixed.
-/

@[expose] public noncomputable section

open Set Function Manifold TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular

local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : V₃) 1
local notation "P" => Fin 2 → ℝ
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ, P) (𝓡∂ 1)
local instance : Fact (Module.finrank ℝ V₃ = 3) := ⟨finrank_euclideanSpace_fin⟩

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ V₃ K} [IsManifold J ∞ N]

/-- F l.315–317, 397–398. The open chamber for supported motions lies in the
manifold interior, also when the ambient manifold has been cut open. -/
structure InteriorInputRegion (J : ModelWithCorners ℝ V₃ K) (N : Type*)
    [TopologicalSpace N] [ChartedSpace K N] where
  /-- The region where the input charts and their supported motions may lie. -/
  chamber : TopologicalSpace.Opens N
  interior : (chamber : Set N) ⊆ J.interior N

/-- F l.315–317. Restrict an allowed open set to the manifold interior before
forming either the ball or the framed-centre configuration space. -/
def InteriorInputRegion.ofOpens (W : TopologicalSpace.Opens N) : InteriorInputRegion J N where
  chamber := W ⊓ ⟨J.interior N, J.isOpen_interior (n := ∞) (by simp)⟩
  interior := inter_subset_right

/-- F l.315–324. A framed point on a standard input sphere in angular coordinates.
The origin gives the marked direction and the derivative on the two coordinate
axes gives its ordered tangential frame. The order records either sign. -/
structure InputAngularChart where
  /-- A smooth parametrization of an angular patch on the unit sphere. -/
  angle : C^∞⟮𝓘(ℝ, P), P; 𝓘(ℝ, V₃), V₃⟯
  unit : ∀ x, ‖angle x‖ = 1
  embedded : IsSmoothEmbedding 𝓘(ℝ, P) 𝓘(ℝ, V₃) ∞ angle

/-- F l.317–324. A product chart from radius one half to three quarters
in the enlarged input ball. -/
def InputAngularChart.product (a : InputAngularChart) :
    C^∞⟮IP, P × unitInterval; 𝓡∂ 3, D₃⟯ where
  val p := ⟨((2 + (p.2 : ℝ)) * (4 : ℝ)⁻¹) • a.angle p.1, by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, a.unit,
      mul_one, abs_of_nonneg (by linarith [p.2.property.1] : 0 ≤ (2 + (p.2 : ℝ)) * (4 : ℝ)⁻¹)]
    linarith [p.2.property.2]⟩
  property := by
    apply (contMDiff_iff_comp_subtypeVal_closedBall (n := 3) (E := V₃)
      (I := IP) (M := P × unitInterval)).mpr
    change ContMDiff IP 𝓘(ℝ, V₃) ∞ (fun p : P × unitInterval =>
      ((2 + (p.2 : ℝ)) * (4 : ℝ)⁻¹) • a.angle p.1)
    exact
      (((contMDiff_const (c := (2 : ℝ))).add
        ((contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp contMDiff_snd)).mul
          (contMDiff_const (c := (4 : ℝ)⁻¹))).smul
        (a.angle.contMDiff.comp contMDiff_fst)

/-- F l.319–324. A product chart at an output or fixed cut port, protected
from the input motions. Its bottom face lies on the boundary and its positive
coordinate points into the complement. -/
structure FixedBankChart (U : InteriorInputRegion J N) where
  /-- The boundary coordinates and the inward collar coordinate. -/
  chart : C^∞⟮IP, P × unitInterval; J, N⟯
  embedded : IsSmoothEmbedding IP J ∞ chart
  bank : ∀ x t, J.IsBoundaryPoint (chart (x, t)) ↔ t = 0
  disjoint_chamber : Disjoint (range chart) (U.chamber : Set N)

/-- The constant angular axis along the central ray of the product chart. -/
def productAxis (j : Fin 2) :
    C^∞⟮𝓡∂ 1, unitInterval; (IP).tangent, TangentBundle IP (P × unitInterval)⟯ where
  val t := ⟨(0, t), (Pi.single j 1, 0)⟩
  property := contMDiff_equivTangentBundleProd_symm.comp
    ((contMDiff_const (c := (⟨0, Pi.single j 1⟩ : TangentBundle 𝓘(ℝ, P) P))).prodMk
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 1) : unitInterval → Type _)))

/-- F l.317–324. Restrict each product chart to its marked ray and push the
two constant boundary axes forward by its differential. -/
def productChartMarkings {ι : Type*} (charts : ι → C^∞⟮IP, P × unitInterval; J, N⟯) :
    TargetCollars J N ι where
  ray i := (charts i).comp ⟨fun t => (0, t), contMDiff_const.prodMk contMDiff_id⟩
  frame i j := ⟨fun t => tangentMap IP J (charts i) (productAxis j t),
    ((charts i).contMDiff.contMDiff_tangentMap (by simp)).comp (productAxis j).contMDiff⟩
  frame_base _ _ _ := rfl

variable {n : ℕ} {U : InteriorInputRegion J N} {ι : Type*}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}

/-- F l.315–324. Each end is labelled by a framed input point or a fixed boundary
chart. The marked points are distinct on each sphere and on the fixed boundary faces. -/
structure ExteriorProductProfile (n : ℕ) (U : InteriorInputRegion J N) (ι : Type*) where
  /-- Input chart and angular mark, or the protected output/cut chart. -/
  port : ι → (Fin n × InputAngularChart) ⊕ FixedBankChart U
  distinct : Injective (fun i => match port i with
    | .inl (k, a) => Sum.inl (k, a.angle 0)
    | .inr b => Sum.inr (b.chart (0, 0)))

namespace ExteriorProductProfile

variable (q : ExteriorProductProfile n U ι)

local notation "Balls" => PositiveInputConfiguration n U.chamber disc ambient

/-- The chart of the actual complementary annulus is the enlarged input
embedding applied to the radial chart of the prescribed point (F l.319–324). -/
def chart (e : Balls) (i : ι) : C^∞⟮IP, P × unitInterval; J, N⟯ :=
  match q.port i with
  | .inl (k, a) => (e.val k).comp a.product
  | .inr b => b.chart

/-- The marked product rays of the enlarged-chart presentation (F l.319–324). -/
def markings (e : Balls) : TargetCollars J N ι := productChartMarkings (q.chart e)

/-- F l.319–324, 391–398. At every fixed collar parameter the marked point
is continuous in the input, including over configurations with empty exterior. -/
theorem continuous_ray (i : ι) (t : unitInterval) :
    Continuous (fun e : Balls => (q.markings e).ray i t) := by
  change Continuous (fun e : Balls => q.chart e i (0, t))
  unfold chart
  cases q.port i with
  | inl ka =>
    change Continuous (fun e : Balls => e.val ka.1 (ka.2.product (0, t)))
    have h : Continuous (fun e : Balls => e.val ka.1) :=
      (continuous_apply ka.1).comp continuous_subtypeVal
    exact ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
      (h.prodMk continuous_const)
  | inr b => exact continuous_const (y := b.chart (0, t))

/-- F l.391–398. A supported motion of the enlarged balls carries the entire
product chart, including its outward half, or fixes it on a protected boundary face. -/
theorem chart_motion {e e' : Balls} (φ : N ≃ₘ⟮J, J⟯ N)
    (carries : ∀ k x, φ (e.val k x) = e'.val k x)
    (fixes : ∀ x ∉ U.chamber, φ x = x) (i : ι) :
    φ.toContMDiffMap.comp (q.chart e i) = q.chart e' i := by
  apply Subtype.ext
  funext p
  unfold chart
  cases q.port i with
  | inl ka => exact carries ka.1 _
  | inr b => exact fixes _ (fun h => Set.disjoint_left.mp b.disjoint_chamber ⟨p, rfl⟩ h)

/-- In particular the two ordered frame representatives transport by the actual
ambient tangent map, along the whole marked ray (F l.319–324, 392–398). -/
theorem frame_motion {e e' : Balls} (φ : N ≃ₘ⟮J, J⟯ N)
    (carries : ∀ k x, φ (e.val k x) = e'.val k x)
    (fixes : ∀ x ∉ U.chamber, φ x = x) (i : ι) (j : Fin 2) (t : unitInterval) :
    tangentMap J J φ ((q.markings e).frame i j t) = (q.markings e').frame i j t := by
  change tangentMap J J φ (tangentMap IP J (q.chart e i) _) =
    tangentMap IP J (q.chart e' i) _
  rw [← q.chart_motion φ carries fixes i]
  exact (tangentMap_comp_at (productAxis j t) φ.toContMDiffMap.mdifferentiableAt
    (q.chart e i).mdifferentiableAt).symm

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ ℝ H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- F l.317–324. Weak Whitney exteriors for the geometric profile. Removing the
open half-ball retains its labelled sphere. Outer and cut boundary faces are exactly the
boundary of the cut-open ambient manifold. -/
abbrev Exterior (source : SourceCollars I M ι) :=
  {x : Balls × FramedCurveMaps I J M N //
    IsFramedCurve x.2 ∧
    range x.2.1 ⊆ (⋃ k, (x.1.val k) '' {z : D₃ | ‖(z : V₃)‖ < 1 / 2})ᶜ ∧
    (∀ y, x.2.1 y ∈ J.boundary N ∪
      ⋃ k, (x.1.val k) '' {z : D₃ | ‖(z : V₃)‖ = 1 / 2} ↔ I.IsBoundaryPoint y) ∧
    MatchesCollars source (q.markings x.1) x.2}

/-- The positive projection for the prescribed geometric profile (F l.391–398). -/
def inputs (source : SourceCollars I M ι) :
    C(q.Exterior (disc := disc) (ambient := ambient) source, Balls) :=
  ⟨fun x => x.val.1, continuous_fst.comp continuous_subtypeVal⟩

end ExteriorProductProfile

end ExoticS4.Annular
