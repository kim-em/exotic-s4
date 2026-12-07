module

public import ExoticS4.Lib.Movie.ReadingFlagSource
public import ExoticS4.Lib.Movie.FlagAdaptedSource
import ExoticS4.Lib.Movie.DistantProjectionSites

/-!
# Frozen sources on the continued physical sheet

F l.589–601. The ordered normal equation on a protected tube controls the
tangent plane even when the source is on the boundary of the compact core.
A projection collision cannot coalesce there, independently of the other
sources in the configuration.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function ContinuousLinearMap TauCeti Metric
open scoped Topology Manifold ContDiff

local notation "V" => FlagSourcePlane
local notation "A" => FlagAmbientSpace
local notation "Q" => FlagProjectionSpace
local notation "Spatial" => (ℝ × ℝ × ℝ)

private def spatialPart : A →L[ℝ] Spatial :=
  let pr := fst ℝ Q ℝ
  ((flagCoordinate 0).comp pr).prod (((flagCoordinate 1).comp pr).prod (snd ℝ Q ℝ))

private theorem spatialPart_surjective : Surjective spatialPart :=
  fun ⟨x,y,d⟩ => ⟨((x,y,0),d),rfl⟩

-- The tangent plane is the full kernel of the two spatial normal equations.
private theorem protected_tangent {u : ProtectedProfilePoint} {C : Set ProtectedProfilePoint}
    (admit : OrdinaryProtectedProfiles C) (hu : u ∈ C)
    {D : V →L[ℝ] A} (inj : Injective D) (normal : ∀ v, u.normal (spatialPart (D v)) = 0) :
    Injective (fun v => (D v).1) ∧ ∃ v, (D v).1.2.2 = 1 := by
  let N := u.normal.comp spatialPart
  have onto : Surjective N := (admit.regular u hu).2.comp spatialPart_surjective
  have rank := N.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at rank
  have dim : Module.finrank ℝ N.toLinearMap.ker = 2 := by
    norm_num [E2, FlagAmbientSpace, FlagProjectionSpace, Module.finrank_prod] at rank
    omega
  have eqker : D.range = N.ker := Submodule.eq_of_le_of_finrank_eq
    (fun _ ⟨v,hv⟩ => hv ▸ normal v) (by
      rw [dim, LinearMap.finrank_range_of_inj (f := D.toLinearMap) inj]
      simp [FlagSourcePlane, Module.finrank_prod])
  have hpair : Injective ((fst ℝ Q ℝ).comp D) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hx
    change (D v).1 = 0 at hx
    have zero := admit.immersed u hu (spatialPart (D v)) (normal v)
      (congrArg Prod.fst hx) (congrArg (fun w : Q => w.2.1) hx)
    apply inj
    rw [D.map_zero]
    exact Prod.ext hx (congrArg (fun w : Spatial => w.2.2) zero)
  refine ⟨hpair, ?_⟩
  let vertical : A := ((0,0,1),0)
  have vk : vertical ∈ N.ker := by
    change u.normal 0 = 0
    exact map_zero _
  obtain ⟨v,hv⟩ := eqker.symm ▸ vk
  exact ⟨v,congrArg (fun w : A => w.1.2.2) hv⟩

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c₀ : SurfaceData X}
  {S : Syntax.{0, v} (Filling H X o c₀)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
/-- The projection is immersive and height is a submersion at any protected
core point of a continued slice satisfying the filling's normal equation.
This includes the frontier of the reading ball (F l.589–601). -/
theorem BallReadingContext.regular_protected_source (b : BallReadingContext S)
    {F : Filling H X o c₀} (product : b.HasProductCollars F) (B : FlagFamily M) (s : ℝ)
    (carrier : B.embed s '' B.core = ballFlagCoordinates '' (readingSurface b.chart.val F).carrier)
    {p : M} (hp : p ∈ B.core)
    (zero : ∀ᶠ q in 𝓝 p, F.surface.f (b.chart.val (ballFlagEquiv.symm (B.embed s q))) = 0)
    (protectedPoint : b.chart.val (ballFlagEquiv.symm (B.embed s p)) ∈
      closure (b.collars : Set X)) :
    ¬ B.IsBranch s p ∧ ¬ B.IsHeightCritical s p := by
  let z := ballFlagEquiv.symm (B.embed s p)
  have mem : z ∈ (readingSurface b.chart.val F).carrier := by
    obtain ⟨w,hw,he⟩ := carrier ▸ mem_image_of_mem (B.embed s) hp
    have h : w = z := (ballFlagEquiv.symm_apply_apply w).symm.trans (congrArg ballFlagEquiv.symm he)
    exact h ▸ hw
  obtain ⟨P,hP,tube,hu⟩ := b.exists_ordinary_profile_at product mem.1 protectedPoint mem.2
  let u : ProtectedProfilePoint := ⟨z,P.profile⟩
  let c := chartAt V p
  let x := c p
  let f := B.embed s ∘ c.symm
  have sf : ContDiffAt ℝ ∞ f x :=
    (B.smooth.contMDiffAt.comp (f := fun q : M => (s,q)) p
      (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt_comp_chartAt_symm
  have center : f x = B.embed s p := congrArg (B.embed s) (c.left_inv (mem_chart_source V p))
  have base : ballFlagEquiv.symm (f x) = z := congrArg ballFlagEquiv.symm center
  have ht : ∀ᶠ w in 𝓝 x, ballFlagEquiv.symm (f w) ∈ P.tube :=
    (ballFlagEquiv.symm.continuous.continuousAt.comp sf.continuousAt).eventually_mem
      (P.tube.isOpen.mem_nhds (show ballFlagEquiv.symm (f x) ∈ P.tube by rw [base]; exact tube))
  have src := mem_chart_source V p
  have back : Tendsto c.symm (𝓝 x) (𝓝 p) :=
    (c.left_inv src) ▸ (c.continuousAt_symm (c.map_source src)).tendsto
  have germ : (P.profile.f ∘ spatialPart ∘ f) =ᶠ[𝓝 x] (fun _ => 0) :=
    (ht.and (back.eventually zero)).mono fun w ⟨hw,hzero⟩ =>
      ((product.2 P hP _ hw).2).symm.trans hzero
  have atz : spatialPart (f x) = ballSpatialCoordinates u.point := by
    rw [center]
    rfl
  have dn : HasFDerivAt P.profile.f u.normal (spatialPart (f x)) :=
    atz.symm ▸ ((b.ordinaryProfiles.regular u hu).1.differentiableAt (by simp)).hasFDerivAt
  have df := sf.differentiableAt (by simp)
  have d0 := ((dn.comp x (spatialPart.hasFDerivAt.comp x df.hasFDerivAt)).fderiv.symm.trans
    (germ.fderiv_eq (𝕜 := ℝ))).trans (hasFDerivAt_const (0 : E2) x).fderiv
  have inj : Injective (fderiv ℝ f x) := by
    rw [show fderiv ℝ f x = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, A) (B.embed s) p from by
      rw [show f = B.embed s ∘ c.symm from rfl, fderiv_comp_chartAt_symm]; rfl]
    exact B.immersion s p
  have ⟨projInj,v,hv⟩ := protected_tangent b.ordinaryProfiles hu inj
    (fun t => DFunLike.congr_fun d0 t)
  have projD : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Q) (B.projection s) p = (fst ℝ Q ℝ).comp (fderiv ℝ f x) := by
    rw [← (show fderiv ℝ (B.projection s ∘ c.symm) x = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Q)
      (B.projection s) p from by rw [fderiv_comp_chartAt_symm]; rfl)]
    exact ((fst ℝ Q ℝ).hasFDerivAt.comp x df.hasFDerivAt).fderiv
  refine ⟨fun h => h (projD.symm ▸ projInj), fun h => ?_⟩
  have dH := ((flagCoordinate 2).hasFDerivAt.comp x
    ((fst ℝ Q ℝ).hasFDerivAt.comp x df.hasFDerivAt)).fderiv
  have dh : fderiv ℝ (B.height s ∘ c.symm) x = 0 := by
    rw [fderiv_comp_chartAt_symm]
    exact h
  exact zero_ne_one ((DFunLike.congr_fun (dH.symm.trans dh) v).symm.trans hv)

/-- Along a moving slice a repeated pair cannot land at a protected product
source. All remaining sources, including active ones, are unrestricted. The
closure here is in the full spacetime configuration space (F l.589–601). -/
theorem BallReadingContext.exclude_protected_collision (b : BallReadingContext S)
    {F : Filling H X o c₀} (product : b.HasProductCollars F) (B : FlagFamily M) (s : ℝ)
    (carrier : B.embed s '' B.core = ballFlagCoordinates '' (readingSurface b.chart.val F).carrier)
    {k : ℕ} {x : Fin k → M} {i j : Fin k} (ne : i ≠ j) (eq : x i = x j) (core : x i ∈ B.core)
    (zero : ∀ᶠ q in 𝓝 (x i), F.surface.f (b.chart.val (ballFlagEquiv.symm (B.embed s q))) = 0)
    (frozen : b.chart.val (ballFlagEquiv.symm (B.embed s (x i))) ∈ closure (b.collars : Set X)) :
    (s,x) ∉ closure (B.multiple k) := fun lim =>
  (b.regular_protected_source product B s carrier core zero frozen).1
    (B.isBranch_of_mem_closure_multiple_of_collision lim ne eq)

/-- Construct a stationary continued physical reading with regular height
and immersive projection at every protected core point, including points on
the reading sphere and the closure of the fixed collars (F l.589–601). -/
theorem BallReadingContext.exists_protected_regular_reading (b : BallReadingContext S)
    {F : Filling H X o c₀} (product : b.HasProductCollars F) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace V M) (_ : IsManifold 𝓘(ℝ, V) ∞ M)
      (B : FlagFamily M), (∀ s, B.embed s = B.embed 0) ∧
      B.embed 0 '' B.core = ballFlagCoordinates '' (readingSurface b.chart.val F).carrier ∧
      ∀ s p, p ∈ B.core → b.chart.val (ballFlagEquiv.symm (B.embed s p)) ∈
        closure (b.collars : Set X) → ¬ B.IsBranch s p ∧ ¬ B.IsHeightCritical s p := by
  obtain ⟨M,top,charts,sm,B,stationary,zero,carrier⟩ :=
    exists_stationary_readingFlag_zero b.chart.property F
  refine ⟨M,top,charts,sm,B,stationary,carrier,fun s p hp frozen => ?_⟩
  exact b.regular_protected_source product B s (stationary s ▸ carrier) hp
    (.of_forall fun q => by rw [stationary s]; exact zero q) frozen

end ExoticS4.Movie
