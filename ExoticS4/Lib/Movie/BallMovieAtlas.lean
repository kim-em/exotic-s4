/-
Changing the reading chart across fragmented filling isotopies (F l.585–601).
-/
module

public import ExoticS4.Lib.Movie.RelativeEndpointSplice
public import ExoticS4.Lib.Movie.FiniteModelCover
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# From relative ball readings to unrestricted movie comparisons

GM.6a produces actual fillings. Choose the reading chart and its protected data
*after* a ball-supported comparison is given. GM.3 in a single such chart still
has the relative contract of `BallMovieTargets`. At a shared filling the two
fragments may have different flags, collars and exterior readings.

The atlas is a proposition about supplied geometric data. Its overlap comparison
must be proved in an independently specified movie language. In particular,
equality of the underlying filling is an input to that proof, not a movie move.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set Metric Filter
open scoped Manifold ContDiff Topology

universe v w

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

/-- F l.596–598. A positive orthogonal change of reading axes gives a chart
on the same ball. The underlying filling and its ordered framing do not move. -/
theorem isBallChart_reframe {β : E4 → X} (hβ : IsBallChart o β) (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : 0 < LinearMap.det R.toLinearEquiv.toLinearMap) : IsBallChart o (β ∘ R) :=
  let ⟨U, hU, hBU, hinj, hloc⟩ := hβ
  ⟨R ⁻¹' U, hU.preimage R.continuous,
    fun y hy => hBU (by simpa only [mem_closedBall_zero_iff, R.norm_map] using hy),
    hinj.comp R.injective.injOn (fun _ hy => hy), fun y hy =>
      ⟨(R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph y).comp (hg := (hloc _ hy).1),
        (hloc _ hy).2.comp (TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_det_pos
          stdOrientation R.toContinuousLinearEquiv hR y)⟩⟩

/-- F l.596–598. Changing reading axes preserves the support of a given motion
and all of its protected collars, independently of whether the new flag is generic. -/
theorem RelativeBallIsotopic.reframe {β : E4 → X} {U : Set X} {F G : Filling H X o c}
    (h : RelativeBallIsotopic β U F G) (R : E4 ≃ₗᵢ[ℝ] E4) :
    RelativeBallIsotopic (β ∘ R) U F G :=
  h.of_ball_subset (by simp only [Set.image_comp, R.image_ball, map_zero, subset_refl]) Subset.rfl

/-- F l.589–598. Inside any prescribed open neighbourhood of the original
closed support ball, choose a larger oriented reading ball. Its boundary has
an open neighbourhood disjoint from the old support, hence protected for the
entire motion. This constructs the room for changing flags before testing
the projected sheet and label data there. -/
theorem exists_larger_reading_chart {β : E4 → X} (hβ : IsBallChart o β)
    {V : Set X} (hV : IsOpen V) (hβV : β '' closedBall (0 : E4) 1 ⊆ V) :
    ∃ (γ : E4 → X) (U : TopologicalSpace.Opens X), IsBallChart o γ ∧ range γ ⊆ V ∧
      β '' closedBall (0 : E4) 1 ⊆ γ '' ball 0 1 ∧
      γ '' sphere 0 1 ⊆ U ∧ Disjoint (β '' closedBall 0 1) (U : Set X) :=
  let ⟨f, K, hK, hfV, hfo, hcover⟩ := exists_oriented_source_embedding hβ hV hβV
  let hcompact := hK.image f.contMDiff.continuous
  let ⟨γ, hγ, hKγ, hγf⟩ := exists_ballChart_cover_compact f hfo hcompact (image_subset_range ..)
  let U : TopologicalSpace.Opens X := ⟨(f '' K)ᶜ, hcompact.isClosed.isOpen_compl⟩
  have hboundary : γ '' sphere 0 1 ⊆ U := fun _ ⟨_, hy, hyx⟩ hmem =>
    let ⟨_, hz, hzy⟩ := hKγ hmem
    let ⟨_, _, hdom, hinj, _⟩ := hγ
    have heq := hinj (hdom (ball_subset_closedBall hz)) (hdom (sphere_subset_closedBall hy))
      (hzy.trans hyx.symm)
    (mem_ball.mp hz).ne (heq.symm ▸ mem_sphere.mp hy)
  ⟨γ, U, hγ, hγf.trans hfV, hcover.trans hKγ, hboundary,
    Set.disjoint_left.mpr fun _ hx hu => hu (hcover hx)⟩

/-- F l.589–598. Every unrestricted fragmented edge already admits a relative
motion in an enlarged chart with a fixed neighbourhood of its outer sphere.
The remaining coverage obligation in `BallMovieAtlas` is to choose such data
compatible with endpoint admission and reading. -/
theorem BallSupportedChange.exists_collared_reading {F G : Filling H X o c}
    (h : BallSupportedChange F G) :
    ∃ (γ : E4 → X) (U : TopologicalSpace.Opens X), IsBallChart o γ ∧
      γ '' sphere 0 1 ⊆ U ∧ RelativeBallIsotopic γ U F G :=
  let ⟨_, hβ, Φ, e, hm, hfix⟩ := h
  let ⟨γ, U, hγ, _, hball, hboundary, hdisj⟩ :=
    exists_larger_reading_chart hβ isOpen_univ (subset_univ _)
  let hsub := Set.image_mono (f := _) (ball_subset_closedBall (x := (0 : E4)) (ε := 1))
  ⟨γ, U, hγ, hboundary, Φ, e, hm,
    fun t x hx => hfix t x (fun hy => hx (hball (hsub hy))),
    fun t x hx => hfix t x (fun hy => Set.disjoint_left.mp hdisj (hsub hy) hx)⟩

/-- F l.587–598. Group the four coordinates of the reading ball as two
coordinates of the still, movie height, and omitted depth, in the convention
of `FlagFamily.projection` and `FlagFamily.height`. -/
def ballFlagCoordinates (z : E4) : FlagAmbientSpace := ((z 0, z 1, z 2), z 3)

/-- F l.587–588 and T4. A regular endpoint cannot have a constant height germ
at any point of its compact source core. -/
theorem RegularFlagSlice.height_not_locally_constant {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] {A : FlagFamily M} {s : ℝ} (h : RegularFlagSlice A s)
    {p : M} (hp : p ∈ A.core) (a : ℝ) : ¬ A.height s =ᶠ[𝓝 p] fun _ => a := fun hflat =>
  let e := chartAt FlagSourcePlane p
  have hcrit : A.IsHeightCritical s p := by
    simpa only [FlagFamily.IsHeightCritical, mfderiv_const, ContinuousLinearMap.comp_zero] using
      (hflat.mfderiv_eq (I := 𝓘(ℝ, FlagSourcePlane)) (I' := 𝓘(ℝ, ℝ)))
  have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa [e] using (e.symm.continuousAt (e.map_source (mem_chart_source _ _))).tendsto
  have hc : A.heightInChart p s =ᶠ[𝓝 (e p)] fun _ => a := hflat.comp_tendsto ht
  have h₂ : iteratedFDeriv ℝ 2 (A.heightInChart p s) (e p) = 0 := by
    simpa only [iteratedFDeriv_const_of_ne two_ne_zero, Pi.zero_apply] using
      (hc.iteratedFDeriv ℝ 2).self_of_nhds
  have hz (v : FlagSourcePlane) : flagHessian (A.heightInChart p s) (e p) v = 0 := by
    simp [flagHessian, h₂]
  have vne : ((1, 0) : FlagSourcePlane) ≠ 0 := by simp
  (h.single p hp (.inr hcrit)).elim (fun hm => hm.2.2.elim
    (fun hd => hd.elim (fun hpos => (hz _).not_gt (hpos _ vne))
      (fun hneg => (hz _).not_lt (hneg _ vne)))
    (fun hi => hi.1.elim fun v hv => (hz v).not_lt hv))
    (fun hb => hb.2.1 hcrit)

/-- Ordinary endpoint in an actual reading chart (F l.587–601). The compact
core is exactly the punctured carrier in the closed ball, in the chosen flag.
The boundaryless source may continue beyond this core. In particular, a
family with no listed exceptional times still owes ordinary-slice regularity. -/
structure OrdinaryBallSlice (β : E4 → X) (F : Filling H X o c) where
  /-- Smooth source of the continued sheet. -/
  Source : Type
  /-- Topology of the continued sheet. -/
  [topology : TopologicalSpace Source]
  /-- Two-dimensional source charts for the height and projection tests. -/
  [charts : ChartedSpace FlagSourcePlane Source]
  /-- Smooth compatibility of the source charts. -/
  [manifold : IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ Source]
  /-- The actual embedding in the reading coordinates. -/
  family : FlagFamily Source
  /-- Outer parameter of this slice. -/
  time : ℝ
  /-- The reading lies on the closed outer parameter interval. -/
  time_mem : time ∈ Icc 0 1
  /-- Exact coverage of the in-ball carrier, including all protected carrier points there. -/
  carrier : family.embed time '' family.core =
    ballFlagCoordinates '' (closedBall 0 1 ∩ β ⁻¹' F.surface.carrier)
  /-- Ordinary Morse, branch and multiple-sheet tests on this actual core. -/
  regular : RegularFlagSlice family time
  /-- This time is suitable for an endpoint reading. -/
  nonexceptional : family.IsNonexceptional time

/-- Spatial coordinates of a still, including omitted depth. The remaining
coordinate `z 2` is movie height (F l.587–598). -/
def ballSpatialCoordinates (z : E4) : ℝ × ℝ × ℝ := (z 0, z 1, z 3)

/-- F l.589–598, 692–713. One open product tube in the chosen height
coordinates. A tube used across a closed band extends beyond its two cuts.
All readings using it share its spatial carrier and ordered normal equation. -/
structure BallProductPatch where
  /-- Padded lower and upper height bounds. -/
  lower : ℝ
  /-- Upper end of the open interval. -/
  upper : ℝ
  /-- Open spatial neighbourhood of the strands in these coordinates. -/
  spatial : TopologicalSpace.Opens (ℝ × ℝ × ℝ)
  /-- Reference strand carrier and full ordered equation, independent of height. -/
  profile : SurfaceData (ℝ × ℝ × ℝ)

namespace BallProductPatch

/-- The ambient tube includes off-sheet points (F l.589–598). -/
def tube (P : BallProductPatch) : TopologicalSpace.Opens E4 :=
  ⟨{z | z 2 ∈ Ioo P.lower P.upper ∧ ballSpatialCoordinates z ∈ P.spatial},
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : E4 => z 2)).inter
      (P.spatial.isOpen.preimage (by unfold ballSpatialCoordinates; fun_prop))⟩

/-- F l.589–598. In the reading chart the actual carrier and its full defining
map agree on the ambient tube with the same spatial profile at every height. -/
def Agrees {X : Type} (P : BallProductPatch) (β : E4 → X) (F : SurfaceData X) : Prop :=
  ∀ z ∈ P.tube, (β z ∈ F.carrier ↔ ballSpatialCoordinates z ∈ P.profile.carrier) ∧
    F.f (β z) = P.profile.f (ballSpatialCoordinates z)

/-- F l.589–598 and T8. The protected normal value agrees even at distinct
heights of different represented fillings, including off-sheet offsets. -/
theorem normal_eq_of_spatial_eq {X : Type} {P : BallProductPatch} {β : E4 → X}
    {F G : SurfaceData X}
    (hF : P.Agrees β F) (hG : P.Agrees β G) {z w : E4} (hz : z ∈ P.tube) (hw : w ∈ P.tube)
    (hs : ballSpatialCoordinates z = ballSpatialCoordinates w) : F.f (β z) = G.f (β w) :=
  (hF z hz).2.trans ((congrArg P.profile.f hs).trans (hG w hw).2.symm)

end BallProductPatch

/-- A physical contact in reading-ball coordinates, with the full spatial
equation supplied by a protected product patch (F l.589–598). Different
patches can describe the very same physical point. -/
structure ProtectedProfilePoint where
  /-- Physical reading-ball coordinates, including height and omitted depth. -/
  point : E4
  /-- The ordered spatial equation and carrier read on a product patch. -/
  profile : SurfaceData (ℝ × ℝ × ℝ)

namespace ProtectedProfilePoint

/-- The two still coordinates and movie height. Depth distinguishes physical
sheets lying above one projected point. -/
def projected (u : ProtectedProfilePoint) : FlagProjectionSpace := (ballFlagCoordinates u.point).1

/-- The differential of this patch's ordered spatial normal equation. -/
noncomputable def normal (u : ProtectedProfilePoint) : (ℝ × ℝ × ℝ) →L[ℝ] E2 :=
  fderiv ℝ u.profile.f (ballSpatialCoordinates u.point)

end ProtectedProfilePoint

/-- All protected contacts described by a system of patches in the active
closed reading ball. The same set is used for every sheet and every patch,
so comparisons can cross patch boundaries (F l.589–598). -/
def protectedProfilePoints (K : Set E4) (patches : Set BallProductPatch) :
    Set ProtectedProfilePoint :=
  {u | u.point ∈ K ∧ ballSpatialCoordinates u.point ∈ u.profile.carrier ∧
    ∃ P ∈ patches, u.point ∈ P.tube ∧ P.profile = u.profile}

/-- Ordinary still profiles on the protected locus (F l.589–598, S8 l.140–144).
Each spatial strand is regularly framed and its planar projection is immersive.
Different points over one projected position have transverse tangent lines.
Three distinct physical points cannot project to that same position and height. -/
structure OrdinaryProtectedProfiles (C : Set ProtectedProfilePoint) : Prop where
  regular : ∀ u ∈ C, ContDiffAt ℝ ∞ u.profile.f (ballSpatialCoordinates u.point) ∧
    Function.Surjective u.normal
  immersed : ∀ u ∈ C, ∀ v : ℝ × ℝ × ℝ, u.normal v = 0 → v.1 = 0 → v.2.1 = 0 → v = 0
  crossing : ∀ u ∈ C, ∀ w ∈ C, u.point ≠ w.point → u.projected = w.projected →
    ∀ v t : ℝ × ℝ × ℝ, u.normal v = 0 → w.normal t = 0 → v ≠ 0 → t ≠ 0 →
      v.1 * t.2.1 - v.2.1 * t.1 ≠ 0
  noTriple : ∀ u ∈ C, ∀ w ∈ C, ∀ t ∈ C, u.projected = w.projected →
    u.projected = t.projected → u.point ≠ w.point → u.point ≠ t.point → w.point = t.point

/-- Restricting the contact set retains all ordinary projected profile tests. -/
theorem OrdinaryProtectedProfiles.mono {C D : Set ProtectedProfilePoint}
    (h : OrdinaryProtectedProfiles C) (hDC : D ⊆ C) : OrdinaryProtectedProfiles D :=
  ⟨fun u hu => h.regular u (hDC hu), fun u hu => h.immersed u (hDC hu),
   fun u hu w hw => h.crossing u (hDC hu) w (hDC hw),
   fun u hu w hw t ht => h.noTriple u (hDC hu) w (hDC hw) t (hDC ht)⟩

/-- F l.585–598. In the oriented coordinates of `chart`, take the first three
coordinates for projection and the third for height. Thus changing the
parametrization can change the flag even with the same ball image. The predicates
are supplied by the reader and must record its actual exterior and collar germs.
Admission requires compatibility on protected configurations, including the
relative endpoint conditions needed by the local reader. -/
structure BallReadingContext (S : Syntax.{0, v} (Filling H X o c)) where
  /-- Oriented parametrized reading ball, possibly larger than the support ball. -/
  chart : {β : E4 → X // IsBallChart o β}
  /-- Open collars fixed by the motion in this reading. -/
  collars : TopologicalSpace.Opens X
  /-- The gluing sphere has a fixed open neighbourhood throughout this choice. -/
  boundary_in_collars : chart.val '' sphere 0 1 ⊆ collars
  /-- Shared product tubes on retained protected contacts. -/
  productPatches : Set BallProductPatch
  /-- Joint projected profile conditions, including contacts from different tubes. -/
  ordinaryProfiles : OrdinaryProtectedProfiles (protectedProfilePoints
    (closedBall 0 1 ∩ chart.val ⁻¹' closure (collars : Set X)) productPatches)
  /-- Additional label and exterior compatibility for this choice. -/
  compatible : Filling H X o c → Prop
  /-- Presentations adapted to the chosen flag, exterior and collars. -/
  adapted : S.Presentation → Prop
  /-- Realization of the movie on the specified ordinary slice, including its
  ordered defining germs, labelled charts, exterior and product collars. -/
  realizesSlice : S.Presentation → (G : Filling H X o c) → OrdinaryBallSlice chart.val G → Prop
  /-- Independently specified relative templates, with this exterior. -/
  localStep : S.Presentation → S.Presentation → Prop

namespace BallReadingContext

variable (b : BallReadingContext S)

/-- Shrinking patches while keeping their spatial profiles preserves the
certificate on all retained physical contacts, including mixed crossings. -/
def refinePatches (patches : Set BallProductPatch)
    (href : ∀ Q ∈ patches, ∃ P ∈ b.productPatches,
      Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube) : BallReadingContext S :=
  { b with
    productPatches := patches
    ordinaryProfiles := b.ordinaryProfiles.mono (fun _ ⟨hK, hc, Q, hQ, hq, he⟩ =>
      let ⟨P, hP, hp, ht⟩ := href Q hQ
      ⟨hK, hc, P, hP, ht hq, hp.symm.trans he⟩) }

/-- F l.587–598, 692–713. Every in-ball contact with the closed protected
region has an open height-product neighbourhood. All the selected tubes use
the context's profiles, including at both padded ends of a retained band. -/
def HasProductCollars (F : Filling H X o c) : Prop :=
  (∀ z ∈ closedBall (0 : E4) 1, b.chart.val z ∈ closure (b.collars : Set X) →
    b.chart.val z ∈ F.surface.carrier → ∃ P ∈ b.productPatches, z ∈ P.tube) ∧
  ∀ P ∈ b.productPatches, P.Agrees b.chart.val F.surface

/-- Every actual protected point of an admitted surface is covered by the
joint certificate, with the same profile that supplies its full product germ. -/
theorem exists_ordinary_profile_at {F : Filling H X o c} (h : b.HasProductCollars F)
    {z : E4} (hz : z ∈ closedBall 0 1) (hC : b.chart.val z ∈ closure (b.collars : Set X))
    (hS : b.chart.val z ∈ F.surface.carrier) :
    ∃ P ∈ b.productPatches, z ∈ P.tube ∧
      (⟨z, P.profile⟩ : ProtectedProfilePoint) ∈ protectedProfilePoints
        (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) b.productPatches :=
  let ⟨P, hP, ht⟩ := h.1 z hz hC hS
  ⟨P, hP, ht, ⟨hz, hC⟩, ((h.2 P hP z ht).1).mp hS, P, hP, ht, rfl⟩

/-- F l.589–598 and T8. Extract an ambient germ of the ordered product
equation at any protected contact, from the very same tube for this context. -/
theorem exists_product_germ {F : Filling H X o c} (h : b.HasProductCollars F)
    {z : E4} (hz : z ∈ closedBall 0 1) (hC : b.chart.val z ∈ closure (b.collars : Set X))
    (hS : b.chart.val z ∈ F.surface.carrier) :
    ∃ P ∈ b.productPatches, z ∈ P.tube ∧
      F.surface.f ∘ b.chart.val =ᶠ[𝓝 z] P.profile.f ∘ ballSpatialCoordinates :=
  let ⟨P, hP, ht⟩ := h.1 z hz hC hS
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ P.tube := P.tube.isOpen.mem_nhds ht
  ⟨P, hP, ht, hnear.mono fun w hw => (h.2 P hP w hw).2⟩

/-- F l.589–598 and T8. Variation in the normal equation between heights
at the same spatial offset, arbitrarily near a protected contact, excludes
a relative product even when the two end slices agree. -/
theorem not_hasProductCollars_of_varying_normal {F : Filling H X o c} {z : E4}
    (hz : z ∈ closedBall 0 1) (hC : b.chart.val z ∈ closure (b.collars : Set X))
    (hS : b.chart.val z ∈ F.surface.carrier)
    (hvar : ∀ N ∈ 𝓝 z, ∃ v ∈ N, ∃ w ∈ N, ballSpatialCoordinates v = ballSpatialCoordinates w ∧
      F.surface.f (b.chart.val v) ≠ F.surface.f (b.chart.val w)) : ¬ b.HasProductCollars F :=
  fun h =>
    let ⟨P, hP, ht⟩ := h.1 z hz hC hS
    let ⟨_, hv, _, hw, hs, hne⟩ := hvar _ (P.tube.isOpen.mem_nhds ht)
    hne (BallProductPatch.normal_eq_of_spatial_eq (h.2 P hP) (h.2 P hP) hv hw hs)

/-- The endpoint movie realizes the regular representative with its common
height-product collar profiles (F l.589–598). -/
def reads (m : S.Presentation) (G : Filling H X o c) (g : OrdinaryBallSlice b.chart.val G) :
    Prop := b.HasProductCollars G ∧ b.realizesSlice m G g

/-- F l.587–598. A raw endpoint must have compatible protected data and
reach an ordinary slice in this very chart by a collar-fixed framed motion. -/
def admissible (F : Filling H X o c) : Prop :=
  b.compatible F ∧ b.HasProductCollars F ∧
    ∃ G, RelativeBallIsotopic b.chart.val b.collars F G ∧ b.HasProductCollars G ∧
      Nonempty (OrdinaryBallSlice b.chart.val G)

/-- F l.587–598. In a common family of permissible reading contexts, an
open nonempty set of flags admitting one endpoint meets a dense set admitting
the other. The same motion realizes the fragment at the selected flag. The
openness and density hypotheses concern full admission in this family, including
the product patches retained in each context. -/
theorem exists_common_reading {P : Type w} [TopologicalSpace P]
    (B : P → BallReadingContext S) {β : E4 → X} {U : Set X} {F G : Filling H X o c}
    (hFG : RelativeBallIsotopic β U F G)
    (hball : ∀ i, β '' ball 0 1 ⊆ (B i).chart.val '' ball 0 1)
    (hcollar : ∀ i, ((B i).collars : Set X) ⊆ U)
    (hopen : IsOpen {i | (B i).admissible F}) (hne : ∃ i, (B i).admissible F)
    (hdense : Dense {i | (B i).admissible G}) :
    ∃ i, (B i).admissible F ∧ (B i).admissible G ∧
      RelativeBallIsotopic (B i).chart.val (B i).collars F G :=
  let ⟨i, hG, hF⟩ := hdense.exists_mem_open hopen hne
  ⟨i, hF, hG, hFG.of_ball_subset (hball i) (hcollar i)⟩

/-- F l.585–598. Attach the movie to an actual regular representative with
the required normalization of the raw endpoint. -/
def representsRel (m : S.Presentation) (F : Filling H X o c) : Prop :=
  b.HasProductCollars F ∧ ∃ G, RelativeBallIsotopic b.chart.val b.collars F G ∧
    ∃ g : OrdinaryBallSlice b.chart.val G, b.reads m G g

/-- F l.587–601. The two represented ordinary endpoints are connected by
an actual collared ambient path in their common reading context. This supplies
the path to perturb on the parameter interior in the local Cerf argument. -/
theorem exists_collared_comparison {m n : S.Presentation} {F G : Filling H X o c}
    (hm : b.representsRel m F) (hn : b.representsRel n G)
    (hFG : RelativeBallIsotopic b.chart.val b.collars F G) :
    ∃ (F' G' : Filling H X o c) (p : OrdinaryBallSlice b.chart.val F')
      (q : OrdinaryBallSlice b.chart.val G'), b.reads m F' p ∧ b.reads n G' q ∧
      ∃ (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (e : Fin F'.n ≃ Fin G'.n),
        RealizesMotion F' G' Φ e ∧ Φ.IsCollared ∧
          (∀ t, ∀ x ∉ b.chart.val '' ball 0 1, Φ (t, x) = x) ∧
          ∀ t, ∀ x ∈ b.collars, Φ (t, x) = x :=
  let ⟨F', hF, p, hp⟩ := hm.2
  let ⟨G', hG, q, hq⟩ := hn.2
  ⟨F', G', p, q, hp, hq, hF.splice_endpoints hFG hG⟩

/-- F l.587–601. The relative language for one reading choice. -/
abbrev syntaxIn := S.relativeRestriction b.admissible b.adapted b.representsRel b.localStep

/-- F l.599–601. Forget the relative data on a whole chain of local templates. -/
theorem forget_moves {m n : b.syntaxIn.Presentation}
    (h : Relation.EqvGen b.syntaxIn.step m n) : Relation.EqvGen S.step m.val n.val :=
  Quot.eqvGen_exact (b.syntaxIn.eval_eq_of_moves (fun p => Quot.mk S.step p.val)
    (fun _ _ hstep => Quot.sound hstep.1) h)

end BallReadingContext

/-- F l.585–601. The four inputs for gluing the fixed-chart GM.3 contracts along
GM.6a. The family may index choices of product collars, coupon and exterior data
in addition to the parametrized chart. Coverage has one common choice per edge.
On overlaps only readings of the *same actual filling* need a change of choice. -/
structure BallMovieAtlas {ι : Type w} (B : ι → BallReadingContext S) : Prop where
  /-- The local presentation, realization, coherence, completeness and soundness obligations. -/
  localTargets : ∀ i, BallMovieTargets S (B i).admissible (B i).adapted (B i).representsRel
    (B i).localStep (B i).chart (B i).collars
  /-- Choose a flag and protected data jointly for the endpoints of this fragment.
  The resulting relative motion retains its actual endpoints and full framed germs. -/
  cover : ∀ {F G}, BallSupportedChange F G → ∃ i, (B i).admissible F ∧
    (B i).admissible G ∧ RelativeBallIsotopic (B i).chart.val (B i).collars F G
  /-- Compare an arbitrary supplied presentation to a chart reading at its own
  filling. This includes endpoint recuts for presentations with different cuts. -/
  recut : ∀ {m F}, S.represents m F → ∃ (i : ι) (hF : (B i).admissible F)
    (p : (B i).syntaxIn.Presentation), (B i).syntaxIn.represents p ⟨F, hF⟩ ∧
      Relation.EqvGen S.step m p.val
  /-- Change flag/collar/exterior at a shared filling by actual global movie
  comparisons, including the prescribed transport of sphere links (F l.596–601). -/
  changeReading : ∀ {i j F} {hi : (B i).admissible F} {hj : (B j).admissible F}
    {p : (B i).syntaxIn.Presentation} {q : (B j).syntaxIn.Presentation},
    (B i).syntaxIn.represents p ⟨F, hi⟩ → (B j).syntaxIn.represents q ⟨F, hj⟩ →
      Relation.EqvGen S.step p.val q.val

namespace BallMovieAtlas

variable {ι : Type w} {B : ι → BallReadingContext S} (A : BallMovieAtlas B)
include A

/-- F l.582–588. Coverage of the stationary fragment gives a movie for each
unrestricted filling, including an intermediate filling with no prior flag. -/
theorem presents : S.Presents := fun F =>
  let ⟨i, hF, _, _⟩ := A.cover (BallSupportedChange.refl F)
  let ⟨m, hm⟩ := (A.localTargets i).presents ⟨F, hF⟩
  ⟨m.val, hm.1⟩

/-- F l.585–601. Splice an arbitrary presentation to any supplied reading of
the same filling, using an endpoint recut and a change of reading choice. -/
theorem presentation_comparison {F : Filling H X o c} {m : S.Presentation}
    (hm : S.represents m F) {i : ι} {hF : (B i).admissible F}
    {q : (B i).syntaxIn.Presentation} (hq : (B i).syntaxIn.represents q ⟨F, hF⟩) :
    Relation.EqvGen S.step m q.val :=
  let ⟨_, _, _, hp, hmp⟩ := A.recut hm
  .trans _ _ _ hmp (A.changeReading hp hq)

/-- F l.587–601. Compare arbitrary endpoint presentations of a single raw
fragment. Only the two readings in the common chosen chart enter local GM.3. -/
theorem ball_complete : S.Complete BallSupportedChange := fun m n F G hm hn hFG =>
  let ⟨i, hF, hG, hrel⟩ := A.cover hFG
  let T := A.localTargets i
  let ⟨p, hp⟩ := T.presents ⟨F, hF⟩
  let ⟨q, hq⟩ := T.presents ⟨G, hG⟩
  let hpq := T.complete p q ⟨F, hF⟩ ⟨G, hG⟩ hp hq hrel
  .trans m p.val n (A.presentation_comparison hm hp)
    (.trans p.val q.val n ((B i).forget_moves hpq)
      (.symm n q.val (A.presentation_comparison hn hq)))

/-- F l.587–601. The unrestricted completeness input to
`Syntax.eval_eq_of_isotopic`. Each transitive join reads its actual intermediate
filling and each reversed edge reverses a finite movie comparison. -/
theorem complete : S.Complete Filling.Isotopic := fun m n F G hm hn hFG =>
  let compareChain := fun {F G : Filling H X o c} (h : Relation.EqvGen BallSupportedChange F G) =>
    Relation.EqvGen.rec
      (motive := fun F G _ => ∀ m n, S.represents m F → S.represents n G →
        Relation.EqvGen S.step m n)
      (fun F G edge m n hm hn => A.ball_complete m n F G hm hn edge)
      (fun F m n hm hn => A.ball_complete m n F F hm hn (BallSupportedChange.refl F))
      (fun _ _ _ rev m n hm hn => .symm _ _ (rev n m hn hm))
      (fun _ G _ _ _ left right m n hm hn =>
        let ⟨p, hp⟩ := A.presents G
        .trans _ _ _ (left m p hm hp) (right p n hp hn)) h
  compareChain (isotopic_local_generation F G hFG) m n hm hn

end BallMovieAtlas

end ExoticS4.Movie
