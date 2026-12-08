/-
Framed exterior spaces for F l.313–324 and l.378–398.
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.Orientation.ClosedBall
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.VectorBundle.FrameBundle
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Framed exteriors in the smooth topology

We use the weak Whitney topology on a parametrized core and its two smooth
tangent-bundle maps. A frame gives a basis in the normal quotient of the core.
A boundary marking can prescribe the germ of this quotient frame along an
inward collar ray. At a fixed target, passage to geometric tangles quotients
out smooth source reparametrization and the choice of tangent representatives.

The same definitions apply to a fixed positive complement and to a fixed
complement equipped with its direction spheres in the real blowup. The
moving positive-ball space below uses maps into the original ambient
manifold and permits the prescribed rays to depend on the input embeddings.
-/

@[expose] public noncomputable section

open Set Filter Function Manifold TauCeti TauCeti.Manifold.Orientation
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular

section Curves

variable {H K M N V : Type*} [TopologicalSpace H] [TopologicalSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {IM : ModelWithCorners ℝ ℝ H} {IN : ModelWithCorners ℝ V K}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold IN 1 N]

/-- Smooth maps specifying a parametrized curve and two tangent lifts of its framing. -/
abbrev FramedCurveMaps (IM : ModelWithCorners ℝ ℝ H) (IN : ModelWithCorners ℝ V K)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (N : Type*) [TopologicalSpace N] [ChartedSpace K N] [IsManifold IN 1 N] :=
  C^∞⟮IM, M; IN, N⟯ × (Fin 2 → C^∞⟮IM, M; IN.tangent, TangentBundle IN N⟯)

/-- The line tangent to an embedded core, as a subspace of the ambient tangent space. -/
def curveTangent (IM : ModelWithCorners ℝ ℝ H) (IN : ModelWithCorners ℝ V K)
    (f : M → N) (x : M) : Submodule ℝ (TangentSpace IN (f x)) :=
  (mfderiv IM IN f x).toLinearMap.range

/-- A representative of a tangent vector at a specified base point, reduced modulo the
tangent line of the embedded core. -/
def normalClass (IM : ModelWithCorners ℝ ℝ H) (f : M → N) (x : M)
    (v : TangentBundle IN N) (h : v.proj = f x) :
    TangentSpace IN (f x) ⧸ curveTangent IM IN f x :=
  (curveTangent IM IN f x).mkQ (h ▸ v.snd)

/-- F l.317–320, l.382. The two lift maps give a basis in the normal quotient at every point,
including endpoints. In an oriented target, the ordered normal basis orients the core. -/
def IsFramedCurve (f : FramedCurveMaps IM IN M N) : Prop :=
  IsSmoothEmbedding IM IN ∞ f.1 ∧
    ∃ h : ∀ i x, (f.2 i x).proj = f.1 x,
      ∀ x, let frame := fun i => normalClass IM f.1 x (f.2 i x) (h i x)
        LinearIndependent ℝ frame ∧ Submodule.span ℝ (range frame) = ⊤

/-- Inward source rays based at all boundary points, indexed by the ends of the tangle.
The rays have the standard one-sided collar germ. -/
structure SourceCollars (IM : ModelWithCorners ℝ ℝ H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (ι : Type*) where
  /-- The boundary points, labelled by the ends in the prescribed profile. -/
  endpoint : ι ≃ {x : M // IM.IsBoundaryPoint x}
  /-- The inward source coordinate at each end. -/
  ray : ι → C^∞⟮𝓡∂ 1, unitInterval; IM, M⟯
  ray_zero : ∀ i, ray i 0 = endpoint i
  collar : ∀ i, IsSmoothEmbedding (𝓡∂ 1) IM ∞ (ray i)

/-- Target product rays and their two tangent lifts. In the application these are radial
at input spheres and longitudinal at the output or the cut boundary faces. -/
structure TargetCollars (IN : ModelWithCorners ℝ V K)
    (N : Type*) [TopologicalSpace N] [ChartedSpace K N] [IsManifold IN 1 N] (ι : Type*) where
  /-- The marked product ray that starts at the end of the exterior tangle. -/
  ray : ι → C^∞⟮𝓡∂ 1, unitInterval; IN, N⟯
  /-- The ordered tangent representatives of the marked frame along the target ray. -/
  frame : ι → Fin 2 → C^∞⟮𝓡∂ 1, unitInterval; IN.tangent, TangentBundle IN N⟯
  frame_base : ∀ i j t, (frame i j t).proj = ray i t

/-- F l.317–324, l.382–384. The spatial core and both normal classes match the
boundary product germs. A representative may differ by a tangent vector. -/
def MatchesCollars {ι : Type*} (source : SourceCollars IM M ι) (target : TargetCollars IN N ι)
    (f : FramedCurveMaps IM IN M N) : Prop :=
  ∃ h : ∀ j x, (f.2 j x).proj = f.1 x,
    ∀ i, ∀ᶠ t : unitInterval in 𝓝 0,
      ∃ he : target.ray i t = f.1 (source.ray i t), ∀ j,
        normalClass IM f.1 (source.ray i t) (f.2 j (source.ray i t))
          (h j (source.ray i t)) =
        normalClass IM f.1 (source.ray i t) (target.frame i j t)
          ((target.frame_base i j t).trans he)

/-- F l.317–324 and l.385–398. A tangle with fixed product markings in a fixed complement.
`region` contains the retained complement and `bank` lists the boundary faces on which the
tangle is allowed to end. The same subtype works for a complement in an ambient manifold or
for an explicitly charted blown-up complement. -/
def FramedExterior {ι : Type*} (source : SourceCollars IM M ι)
    (target : TargetCollars IN N ι) (region bank : Set N) :=
  {f : FramedCurveMaps IM IN M N //
    IsFramedCurve f ∧ range f.1 ⊆ region ∧
      (∀ x, f.1 x ∈ bank ↔ IM.IsBoundaryPoint x) ∧ MatchesCollars source target f}

instance [IsManifold IM ∞ M] [IsManifold IN ∞ N]
    {ι : Type*} (source : SourceCollars IM M ι) (target : TargetCollars IN N ι)
    (region bank : Set N) : TopologicalSpace (FramedExterior source target region bank) :=
  inferInstanceAs (TopologicalSpace {f : FramedCurveMaps IM IN M N //
    IsFramedCurve f ∧ range f.1 ⊆ region ∧
      (∀ x, f.1 x ∈ bank ↔ IM.IsBoundaryPoint x) ∧ MatchesCollars source target f})

/-- Changes of parametrization and tangent representatives preserve the actual normal frame. -/
def SameGeometricExterior {ι : Type*} {source : SourceCollars IM M ι}
    {target : TargetCollars IN N ι} {region bank : Set N}
    (f g : FramedExterior source target region bank) : Prop :=
  ∃ d : M ≃ₘ⟮IM, IM⟯ M, ∀ x, ∃ he : g.val.1 (d x) = f.val.1 x, ∀ j,
    normalClass IM f.val.1 x (f.val.2 j x) (f.property.1.2.choose j x) =
    normalClass IM f.val.1 x (g.val.2 j (d x))
      ((g.property.1.2.choose j (d x)).trans he)

/-- F l.317–324. Geometric exteriors quotient the smooth parametrized space by changes
of parametrization and tangent representatives. -/
def GeometricFramedExterior {ι : Type*} (source : SourceCollars IM M ι)
    (target : TargetCollars IN N ι) (region bank : Set N) :=
  Quot (SameGeometricExterior (source := source) (target := target)
    (region := region) (bank := bank))

instance [IsManifold IM ∞ M] [IsManifold IN ∞ N] {ι : Type*}
    (source : SourceCollars IM M ι) (target : TargetCollars IN N ι) (region bank : Set N) :
    TopologicalSpace (GeometricFramedExterior source target region bank) :=
  TopologicalSpace.coinduced
    (Quot.mk (SameGeometricExterior (source := source) (target := target)
      (region := region) (bank := bank))) inferInstance

end Curves

section PositiveInputs

local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : V₃) 1

variable {V K N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace K] {IN : ModelWithCorners ℝ V K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold IN 1 N]

/-- F l.317–318, l.381 and l.386. The space of labelled positive input balls.
Their closed images are disjoint and lie in the allowed open chambers. Taking the allowed
set to be the interior with the cut collars deleted keeps the entire balls clear of the boundary
faces. -/
def PositiveInputConfiguration (n : ℕ) (U : Set N)
    (discOrientation : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3))
    (ambientOrientation : TauCeti.Manifold.Orientation IN N (Fin 3)) :=
  {e : Fin n → C^∞⟮𝓡∂ 3, D₃; IN, N⟯ //
    (∀ i, IsSmoothEmbedding (𝓡∂ 3) IN ∞ (e i) ∧ range (e i) ⊆ U ∧
      ∀ x, IsOrientationPreservingAt discOrientation ambientOrientation (e i) x) ∧
    Pairwise (fun i j => Disjoint (range (e i)) (range (e j)))}

instance [IsManifold IN ∞ N] (n : ℕ) (U : Set N)
    (discOrientation : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3))
    (ambientOrientation : TauCeti.Manifold.Orientation IN N (Fin 3)) :
    TopologicalSpace (PositiveInputConfiguration n U discOrientation ambientOrientation) :=
  inferInstanceAs (TopologicalSpace {e : Fin n → C^∞⟮𝓡∂ 3, D₃; IN, N⟯ //
    (∀ i, IsSmoothEmbedding (𝓡∂ 3) IN ∞ (e i) ∧ range (e i) ⊆ U ∧
      ∀ x, IsOrientationPreservingAt discOrientation ambientOrientation (e i) x) ∧
    Pairwise (fun i j => Disjoint (range (e i)) (range (e j)))})

namespace PositiveInputConfiguration

variable {n : ℕ} {U : Set N}
  {discOrientation : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambientOrientation : TauCeti.Manifold.Orientation IN N (Fin 3)}

/-- The exterior retains every input sphere and removes just the interiors of the balls. -/
def complementRegion (e : PositiveInputConfiguration n U discOrientation ambientOrientation) :
    Set N :=
  (⋃ i, (e.val i) '' {x | ¬ (𝓡∂ 3).IsBoundaryPoint x})ᶜ

/-- The input spheres and the original boundary are the boundary faces of the positive exterior. -/
def complementBank (e : PositiveInputConfiguration n U discOrientation ambientOrientation) :
    Set N :=
  {x | IN.IsBoundaryPoint x} ∪ ⋃ i, (e.val i) '' {x | (𝓡∂ 3).IsBoundaryPoint x}

end PositiveInputConfiguration

variable {H M : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ ℝ H}
  [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {U : Set N} {ι : Type*}
  {discOrientation : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambientOrientation : TauCeti.Manifold.Orientation IN N (Fin 3)}

variable (source : SourceCollars IM M ι)
  (ports : PositiveInputConfiguration n U discOrientation ambientOrientation → TargetCollars IN N ι)

/-- F l.313–324. The positive exterior space for a prescribed collared input profile.
The ray markings are supplied by the chosen input and output collar charts. The topology
is induced from the input ball maps, the core map and the two lifts in the original ambient
manifold. In the cut version, take the ambient manifold cut open at the retained levels. -/
def PositiveFramedExterior :=
  {a : PositiveInputConfiguration n U discOrientation ambientOrientation ×
      FramedCurveMaps IM IN M N //
    IsFramedCurve a.2 ∧ range a.2.1 ⊆ a.1.complementRegion ∧
      (∀ x, a.2.1 x ∈ a.1.complementBank ↔ IM.IsBoundaryPoint x) ∧
      MatchesCollars source (ports a.1) a.2}

variable [IsManifold IM ∞ M] [IsManifold IN ∞ N]

instance : TopologicalSpace (PositiveFramedExterior source ports) :=
  inferInstanceAs (TopologicalSpace {a : PositiveInputConfiguration n U
      discOrientation ambientOrientation × FramedCurveMaps IM IN M N //
    IsFramedCurve a.2 ∧ range a.2.1 ⊆ a.1.complementRegion ∧
      (∀ x, a.2.1 x ∈ a.1.complementBank ↔ IM.IsBoundaryPoint x) ∧
      MatchesCollars source (ports a.1) a.2})

/-- F l.391–398. Forget the tangle and retain the labelled input embeddings. -/
def positiveInputs :
    C(PositiveFramedExterior source ports, PositiveInputConfiguration n U
      discOrientation ambientOrientation) :=
  ⟨fun a => a.val.1, continuous_fst.comp continuous_subtypeVal⟩

/-- The fiber over a positive embedding tuple has the topology of the framed tangle
space in its fixed marked complement (F l.392–393). -/
def positiveExteriorFiber
    (e : PositiveInputConfiguration n U discOrientation ambientOrientation) :
    {a : PositiveFramedExterior source ports // a.val.1 = e} ≃ₜ
      FramedExterior source (ports e) e.complementRegion e.complementBank where
  toFun a := ⟨a.val.val.2, by
    have he : a.val.val.1 = e := a.property
    simpa only [← he] using a.val.property⟩
  invFun f := ⟨⟨(e, f.val), f.property⟩, rfl⟩
  left_inv := fun a => Subtype.ext (Subtype.ext (Prod.ext a.property.symm rfl))
  right_inv := fun _ => rfl
  continuous_toFun := by
    have h : Continuous (fun a : PositiveFramedExterior source ports => a.val.2) :=
      continuous_snd.comp continuous_subtypeVal
    exact (h.comp (continuous_subtypeVal (p := fun a : PositiveFramedExterior source ports =>
      a.val.1 = e))).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun f : FramedExterior source (ports e)
        e.complementRegion e.complementBank => (e, f.val)) :=
      continuous_const.prodMk continuous_subtypeVal
    exact (h.subtype_mk _).subtype_mk _

end PositiveInputs

section LinearInputs

local notation "D₃" => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {V K N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace K] {IN : ModelWithCorners ℝ V K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold IN 1 N]

/-- F l.386–390. Genuine centres have distinct positions and carry their full
orientation-preserving linear frames. The topology comes from the tangent frame bundle. -/
abbrev LinearInputConfiguration (n : ℕ) (U : Set N)
    (coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3))
    (ambient : TauCeti.Manifold.Orientation IN N (Fin 3)) :=
  {e : Fin n → FrameBundle ℝ 3 V (TangentSpace IN (M := N)) //
    (∀ i, (e i).proj ∈ U ∧
      _root_.Orientation.map (Fin 3) (e i).frameEquiv.toLinearEquiv coordinates =
        ambient.orientationAt (e i).proj) ∧ Injective (fun i => (e i).proj)}

/-- The origin of the standard closed input disc. -/
def inputDiscOrigin : D₃ := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- F l.387–390. Extract the centre and the entire differential of each parametrized ball
in a chosen oriented coordinate frame at the origin of the source disc. -/
def positiveInputJet {n : ℕ} {U : Set N}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation IN N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin)
    (balls : PositiveInputConfiguration n U disc ambient) :
    LinearInputConfiguration n U coordinates ambient := by
  have h (i : Fin n) :=
    (isOrientationPreservingAt_iff disc ambient (balls.val i) inputDiscOrigin).mp
      ((balls.property.1 i).2.2 inputDiscOrigin)
  let jet (i : Fin n) : FrameBundle ℝ 3 V (TangentSpace IN (M := N)) :=
    FrameBundle.mk (balls.val i inputDiscOrigin) (frame.trans (h i).choose)
  refine ⟨jet, ?_, ?_⟩
  · intro i
    refine ⟨(balls.property.1 i).2.1 ⟨inputDiscOrigin, rfl⟩, ?_⟩
    let d := (h i).choose
    change _root_.Orientation.map (Fin 3) (jet i).frameEquiv.toLinearEquiv coordinates =
      ambient.orientationAt (balls.val i inputDiscOrigin)
    have hjet : (jet i).frameEquiv = frame.trans d :=
      ContinuousLinearEquiv.ext (funext fun v => FrameBundle.frameEquiv_apply (jet i) v)
    calc
      _ = _root_.Orientation.map (Fin 3) (frame.trans d).toLinearEquiv coordinates := by
        exact congrArg (fun e : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace IN (balls.val i inputDiscOrigin) =>
          _root_.Orientation.map (Fin 3) e.toLinearEquiv coordinates) hjet
      _ = _root_.Orientation.map (Fin 3) d.toLinearEquiv
          (_root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates) :=
        _root_.Orientation.map_trans (ι := Fin 3) frame.toLinearEquiv d.toLinearEquiv coordinates
      _ = _ := by rw [hframe]; exact (h i).choose_spec.2
  · intro i j hij
    by_contra hne
    exact (Set.disjoint_left.mp (balls.property.2 hne))
      ⟨inputDiscOrigin, rfl⟩ ⟨inputDiscOrigin, hij.symm⟩

end LinearInputs

section LocalSections

local notation "D₃" => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {V K N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace K] {IN : ModelWithCorners ℝ V K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold IN ∞ N]

/-- The supported local isotopy section in the weak Whitney topology used in F l.391–398.
Nearby input data are reached by an ambient path from the identity. The ambient maps
and their inverses vary continuously as smooth maps. The motion at the reference
configuration is stationary and the entire family fixes the complement of a common
compact subset of the allowed open region. -/
def HasSupportedLocalInputMotions (B : Type*) [TopologicalSpace B] (U : TopologicalSpace.Opens N)
    (carries : (N ≃ₘ⟮IN, IN⟯ N) → B → B → Prop) : Prop :=
  ∀ b : B, ∃ (W : TopologicalSpace.Opens B) (hb : b ∈ W)
      (L : Set N) (Φ : W → unitInterval → N ≃ₘ⟮IN, IN⟯ N),
    IsCompact L ∧ L ⊆ (U : Set N) ∧
    (Continuous (fun p : W × unitInterval => (Φ p.1 p.2).toContMDiffMap)) ∧
    (Continuous (fun p : W × unitInterval => (Φ p.1 p.2).symm.toContMDiffMap)) ∧
    (∀ b' y, Φ b' 0 y = y) ∧
    (∀ t y, Φ ⟨b, hb⟩ t y = y) ∧
    (∀ b' t, ∀ y ∉ L, Φ b' t y = y) ∧
    ∀ b', carries (Φ b' 1) b b'

/-- F l.391–398, positive inputs. Ambient maps match the full parametrizations of the
closed balls. Applying the statement to enlarged inputs retains their chosen collar germs. -/
def HasSupportedBallSections (n : ℕ) (U : TopologicalSpace.Opens N)
    (disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3))
    (ambient : TauCeti.Manifold.Orientation IN N (Fin 3)) : Prop :=
  HasSupportedLocalInputMotions (IN := IN) (PositiveInputConfiguration n U disc ambient) U
    (fun Φ e e' => ∀ i x, Φ (e.val i x) = e'.val i x)

/-- F l.387–398, infinitesimal inputs. Ambient maps match the positions and full
linear frames. Their derivatives therefore also specify the direction-sphere maps. -/
def HasSupportedLinearSections (n : ℕ) (U : TopologicalSpace.Opens N)
    (coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3))
    (ambient : TauCeti.Manifold.Orientation IN N (Fin 3)) : Prop :=
  HasSupportedLocalInputMotions (IN := IN) (LinearInputConfiguration n U coordinates ambient) U
    (fun Φ c c' => ∀ i, ∃ h : Φ (c.val i).proj = (c'.val i).proj,
      ∀ v, (h ▸ mfderiv IN IN Φ (c.val i).proj ((c.val i).frameEquiv v)) =
        (c'.val i).frameEquiv v)

end LocalSections


end ExoticS4.Annular
