module

public import ExoticS4.Lib.Annular.SimultaneousPolarMotion
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction

/-!
# Framed curves in a simultaneous incidence complement

F 315–324, 381–398. All signed polar coordinate lifts of the same strand must
blow down to its physical curve and the same two physical tangent lifts.
At an exceptional sphere the normal basis is tested in that sphere's
three-dimensional radial chart. In the complement it is tested in physical
coordinates. The joint curve distinguishes different directions at one centre.
-/

@[expose] public noncomputable section

open Set Filter Function Manifold Metric TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular.SimultaneousPolarMotion

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Y" => ℝ × sphere (0 : E) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local notation "Diff" => E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E
local instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp⟩

universe u
variable {H : Type*} {M : Type u} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]
  {n : ℕ} (a : Fin n → E)

/-- F 387–390. The physical position at a signed polar lift. -/
def world (c : E) : C^∞⟮J,Y; 𝓘(ℝ,E),E⟯ :=
  ⟨fun y ↦ c + y.1 • y.2.val, contMDiff_const.add (contMDiff_fst.smul
    (contMDiff_coe_sphere.comp contMDiff_snd))⟩

/-- F 387–393. Compatibility of the world and all the labelled polar lifts
includes both tangent representatives, even when their blowdowns lose rank. -/
def Compatible (f : Readings I M n) : Prop :=
  ∀ i, MovingPolarExterior.mapCurve (world (a i)) (f.2 i) = f.1 ∧
    ∀ x, 0 ≤ ((f.2 i).1 x).1

omit [IsManifold I ∞ M] in
private theorem world_push (φ : Diff) (c : E) (f : FramedCurveMaps I J M Y) :
    MovingPolarExterior.mapCurve (world (φ c))
      (MovingPolarExterior.mapCurve (polarDiffeomorph φ c).toContMDiffMap f) =
    MovingPolarExterior.mapCurve φ.toContMDiffMap (MovingPolarExterior.mapCurve (world c) f) := by
  have eqn : (world (φ c)) ∘ (polarDiffeomorph φ c) = φ ∘ world c := funext (polar_world φ c)
  refine Prod.ext (ContMDiffMap.ext fun x ↦ polar_world φ c _) (funext fun j ↦
    ContMDiffMap.ext fun x ↦ ?_)
  exact ((tangentMap_comp_at (f := (polarDiffeomorph φ c)) (g := world (φ c))
    (f.2 j x) (world (φ c)).mdifferentiableAt ((polarDiffeomorph φ c).mdifferentiable
      (by simp) _)).symm.trans (congrArg (fun g ↦ tangentMap J 𝓘(ℝ,E) g (f.2 j x)) eqn)).trans
        (tangentMap_comp_at (f := world c) (g := φ) _ (φ.mdifferentiable (by simp) _)
          (world c).mdifferentiableAt)

omit [IsManifold I ∞ M] in
theorem Compatible.push {f : Readings I M n} (hf : Compatible a f) (φ : Diff) :
    Compatible (φ ∘ a) (push a φ f) :=
  fun i ↦ ⟨(world_push φ (a i) (f.2 i)).trans (congrArg
    (MovingPolarExterior.mapCurve φ.toContMDiffMap) (hf i).1),
    fun x ↦ (polar_nonneg φ (a i) _).mpr ((hf i).2 x)⟩

section OpenSource

variable {V K N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {L : ModelWithCorners ℝ V K} [IsManifold L ∞ N]

/-- Restrict the core and both frame representatives to the same open part of the strand. -/
def restrictCurve (f : FramedCurveMaps I L M N) (O : TopologicalSpace.Opens M) :
    FramedCurveMaps I L O N := (f.1.restrict O, fun j ↦ (f.2 j).restrict O)

/-- The three-dimensional chart sees a smooth embedded arc with a basis of its
normal quotient on a neighbourhood of the specified source point. -/
def FramedNear (f : FramedCurveMaps I L M N) (x : M) : Prop :=
  ∃ O : TopologicalSpace.Opens M, x ∈ O ∧ IsFramedCurve (restrictCurve f O)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ V] in
theorem FramedNear.push {f : FramedCurveMaps I L M N} {x : M} (hf : FramedNear f x)
    (d : N ≃ₘ⟮L, L⟯ N) : FramedNear (MovingPolarExterior.mapCurve d.toContMDiffMap f) x :=
  let ⟨O,hx,hf⟩ := hf
  ⟨O,hx,show IsFramedCurve (restrictCurve _ O) from
    (show pushFramedCurve d (restrictCurve f O) =
      restrictCurve (MovingPolarExterior.mapCurve d.toContMDiffMap f) O from
      Prod.ext (ContMDiffMap.ext fun y ↦ by simp [restrictCurve, pushFramedCurve,
        MovingPolarExterior.mapCurve]) (funext fun j ↦ ContMDiffMap.ext fun y ↦ by
          simp only [restrictCurve, pushFramedCurve, MovingPolarExterior.mapCurve,
            exteriorTangentMap, ContMDiffMap.restrict_apply]
          exact congrArg (tangentMap L L d) ((f.2 j).restrict_apply O y))) ▸ hf.push d⟩

end OpenSource

/-- F 315–319, 386–393. The core is embedded in the simultaneous incidence space.
Near an ordinary point use physical coordinates. At an exceptional sphere use
that input's polar coordinates for the immersion and the normal quotient basis. -/
structure Framed (f : Readings I M n) : Prop where
  compatible : Compatible a f
  embedded : Topology.IsEmbedding (fun x ↦ (f.1.1 x, fun i ↦ (f.2 i).1 x))
  world_base : ∀ j x, (f.1.2 j x).proj = f.1.1 x
  polar_base : ∀ i j x, ((f.2 i).2 j x).proj = (f.2 i).1 x
  ordinary : ∀ x, f.1.1 x ∉ range a → FramedNear f.1 x
  exceptional : ∀ i x, f.1.1 x = a i → FramedNear (f.2 i) x

omit [IsManifold I ∞ M] in
/-- F 387–393. The ambient motion preserves the actual chartwise embedding
and normal-frame conditions of a strand passing through several input charts. -/
theorem Framed.push {f : Readings I M n} (hf : Framed a f) (φ : Diff) :
    Framed (φ ∘ a) (push a φ f) where
  compatible := hf.compatible.push a φ
  embedded := (φ.toHomeomorph.prodCongr (Homeomorph.piCongrRight
    (fun i ↦ (polarDiffeomorph φ (a i)).toHomeomorph))).isEmbedding.comp hf.embedded
  world_base j x := congrArg φ (hf.world_base j x)
  polar_base i j x := congrArg (polarDiffeomorph φ (a i)) (hf.polar_base i j x)
  ordinary x h := (hf.ordinary x (fun ⟨i,hi⟩ ↦ h ⟨i,congrArg φ hi⟩)).push φ
  exceptional i x h := (hf.exceptional i x (φ.injective h)).push (polarDiffeomorph φ (a i))

variable {ι : Type*} (source : SourceCollars I M ι)

/-- Markings of the prescribed ends in the world and signed polar coordinates.
A fixed boundary face has a fixed world marking. Its polar lifts generally
change when a centre moves, even for a stationary physical ray (F 397–398). -/
structure Markings (n : ℕ) (ι : Type*) where
  /-- Physical rays and their two prescribed tangent representatives. -/
  physical : TargetCollars 𝓘(ℝ,E) E ι
  /-- Signed polar lifts of the rays and tangent representatives, one for each input. -/
  radial : Fin n → TargetCollars J Y ι

/-- F 315–324, 381–393. The prescribed complement with physical region and
cut boundary faces. Interior points of a proper strand miss all the boundary faces.
The equalities of normal classes on collar germs use each chart's own tangent line. -/
structure Prescribed (marks : Markings n ι) (region bank : Set E) (f : Readings I M n) :
    Prop extends Framed a f where
  retained : ∀ x, f.1.1 x ∈ region
  proper : ∀ x, f.1.1 x ∈ bank ∪ range a ↔ I.IsBoundaryPoint x
  physical_germs : MatchesCollars source marks.physical f.1
  radial_germs : ∀ i, MatchesCollars source (marks.radial i) (f.2 i)

/-- The two sets of prescribed product rays and their tangent markings agree
as germs under the physical map and the induced polar maps (F 319–324). -/
structure Carries (φ : Diff) (v w : Markings n ι) : Prop where
  physical : CarriesCollars φ v.physical w.physical
  radial : ∀ i, CarriesCollars (polarDiffeomorph φ (a i)) (v.radial i) (w.radial i)

omit [IsManifold I ∞ M] in
theorem Prescribed.push {f : Readings I M n} {v w : Markings n ι} {R K : Set E}
    (hf : Prescribed a source v R K f) (φ : Diff) (h : Carries a φ v w)
    (hR : ∀ x, φ x ∈ R ↔ x ∈ R) (hK : ∀ x, φ x ∈ K ↔ x ∈ K) :
    Prescribed (φ ∘ a) source w R K (push a φ f) where
  toFramed := hf.toFramed.push a φ
  retained x := (hR _).mpr (hf.retained x)
  proper x := (or_congr (hK _) (show φ (f.1.1 x) ∈ range (φ ∘ a) ↔ f.1.1 x ∈ range a from
    ⟨fun ⟨i,hi⟩ ↦ ⟨i,φ.injective hi⟩, fun ⟨i,hi⟩ ↦ ⟨i,congrArg φ hi⟩⟩)).trans (hf.proper x)
  physical_germs := hf.physical_germs.push φ h.physical
  radial_germs i := (hf.radial_germs i).push (polarDiffeomorph φ (a i)) (h.radial i)

theorem Carries.inverse {φ : Diff} {v w : Markings n ι} (h : Carries a φ v w) :
    Carries (φ ∘ a) φ.symm w v :=
  ⟨h.physical.symm φ, fun i ↦ (h.radial i).symm (polarDiffeomorph φ (a i))⟩

section TransportMarkings

variable {D L N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace L] [TopologicalSpace N] [ChartedSpace L N]
  {A : ModelWithCorners ℝ D L} [IsManifold A ∞ N]

/-- Postcompose a full marked ray and its two tangent lifts. -/
def moveRays (φ : N ≃ₘ⟮A, A⟯ N) (m : TargetCollars A N ι) : TargetCollars A N ι where
  ray i := φ.toContMDiffMap.comp (m.ray i)
  frame i j := (exteriorTangentMap φ).comp (m.frame i j)
  frame_base i j t := congrArg φ (m.frame_base i j t)

/-- The transported prescription carries the entire collar ray (F 319–324). -/
theorem carries_moveRays (φ : N ≃ₘ⟮A, A⟯ N) (m : TargetCollars A N ι) :
    CarriesCollars φ m (moveRays φ m) :=
  fun _ ↦ Eventually.of_forall fun _ ↦ ⟨rfl,fun _ ↦ rfl⟩

end TransportMarkings

/-- F 388–398. A simultaneous motion gives markings throughout the whole
complement directly from its world action and its canonical polar lifts. -/
def Markings.move (v : Markings n ι) (φ : Diff) : Markings n ι where
  physical := moveRays φ v.physical
  radial i := moveRays (polarDiffeomorph φ (a i)) (v.radial i)

theorem Markings.carries_move (v : Markings n ι) (φ : Diff) : Carries a φ v (v.move a φ) :=
  ⟨carries_moveRays _ _,fun _ ↦ carries_moveRays _ _⟩

/-- A stationary physical neighbourhood fixes tangent representatives there,
including at a cut port whose polar lifts change (F 382–384, 397–398). -/
theorem tangentMap_eq_of_fixed {φ : Diff} (z : TangentBundle 𝓘(ℝ, E) E)
    (hz : ⇑φ =ᶠ[𝓝 z.proj] id) : tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E) φ z = z := by
  have hd : fderiv ℝ φ z.proj = ContinuousLinearMap.id ℝ E := hz.fderiv_eq.trans fderiv_id
  have fixed : φ z.proj = z.proj := hz.eq_of_nhds
  have cast_eq (p q : E) (v : TangentSpace 𝓘(ℝ,E) p) (he : q = p) :
      HEq ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v)) v := by
    subst q
    simp
  exact Bundle.TotalSpace.ext fixed (by
    simpa [tangentMap, mfderiv_eq_fderiv, hd] using cast_eq _ _ z.snd fixed)

/-- F 397–398. On a fixed physical cut collar the moved markings recover
the original physical ray and both original tangent vectors pointwise. -/
theorem Markings.fixed_bank (v : Markings n ι) (φ : Diff) (i : ι) (t : unitInterval)
    (hf : ⇑φ =ᶠ[𝓝 (v.physical.ray i t)] id) :
    (v.move a φ).physical.ray i t = v.physical.ray i t ∧
      ∀ j, (v.move a φ).physical.frame i j t = v.physical.frame i j t :=
  ⟨hf.eq_of_nhds,fun j ↦ tangentMap_eq_of_fixed _ ((v.physical.frame_base i j t) ▸ hf)⟩

end ExoticS4.Annular.SimultaneousPolarMotion
