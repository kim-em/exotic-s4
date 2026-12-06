/-
Compressing a lasagna filling into a ball: a filling whose balls and surface lie inside an
embedded ball is a multiple of the empty filling.
-/
module

public import ExoticS4.Lib.Lasagna.Map
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# Fillings inside a ball

X l.62-64: "any filling of `S⁴` misses a point, so lies in a ball and evaluates to a multiple of
the empty surface." This file proves the second half for any closed four-manifold `W`
(`Skein.exists_mk_eq_smul_mk_empty`): if the input balls and the surface of a filling `F` lie
inside an oriented embedded ball `β`, then `[F] = a • [∅]`.

The proof follows the relations of the skein module. Reading `F` in the chart `β` gives a
filling `G` of the four-ball with empty boundary link (`Filling.pullback`). The filling
`Filling.capped β w`, with the single input ball `β`, the empty link, the empty surface and the
label `w = A.ev G`, becomes `F` on substituting `G` (`Filling.isSubst_capped_pullback`). If
`A.H ∅` is spanned by the evaluation `A.ev ∅` of the empty diagram, then `w = a • A.ev ∅`, and
substituting the empty diagram into `Filling.capped β (A.ev ∅)` gives the empty filling.

`IsBallChart.exists_factor` reads a ball chart whose ball lies inside `β` in the chart `β`.
-/

@[expose] public section

noncomputable section

namespace ExoticS4

open scoped Manifold ContDiff Topology
open Metric Set Filter TauCeti.Manifold.Orientation

section Congr

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [FiniteDimensional ℝ E']
  {ι : Type*} [Fintype ι] [IsManifold I 1 M] [IsManifold I' 1 M']

/-- Orientation preservation at a point only depends on the germ of the map. -/
theorem isOrientationPreservingAt_congr {o : TauCeti.Manifold.Orientation I M ι}
    {o' : TauCeti.Manifold.Orientation I' M' ι} {f g : M → M'} {x : M}
    (h : IsOrientationPreservingAt o o' f x) (hfg : g =ᶠ[𝓝 x] f) :
    IsOrientationPreservingAt o o' g x := by
  obtain ⟨e, he, ho⟩ := (isOrientationPreservingAt_iff _ _ _ _).1 h
  have hx : g x = f x := hfg.eq_of_nhds
  refine (isOrientationPreservingAt_iff _ _ _ _).2
    ⟨e.trans (tangentSpaceCast I' (f x) (g x)), ?_, ?_⟩
  · rw [hfg.mfderiv_eq, ← he]
    rfl
  · have key : ∀ (y : M') (hy : y = f x), _root_.Orientation.map ι
        (e.trans (tangentSpaceCast I' (f x) y)).toLinearEquiv (o.orientationAt x) =
          o'.orientationAt y := by
      intro y hy
      subst hy
      have : e.trans (tangentSpaceCast I' (f x) (f x)) = e := by
        ext v
        rfl
      rw [this]
      exact ho
    exact key _ hx

end Congr

variable {H : FramedLink → Type}
  {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

omit [IsManifold (𝓡 4) ∞ W] in
/-- The empty surface is a framed surface. -/
theorem isFramedSurface_empty (hole : Set W) : IsFramedSurface (SurfaceData.empty W) hole where
  isClosed := isClosed_empty
  disjoint := by simp [SurfaceData.empty]
  f_eq_zero := by simp [SurfaceData.empty]
  smooth := by simp [SurfaceData.empty]
  zeros := by simp [SurfaceData.empty]
  submersion := by simp [SurfaceData.empty]

theorem IsBallChart.continuousOn {β : E4 → W} (hβ : IsBallChart o β) :
    ContinuousOn β (closedBall (0 : E4) 1) := by
  obtain ⟨U, -, hBU, -, hloc⟩ := hβ
  exact fun y hy => (hloc y (hBU hy)).1.contMDiffAt.continuousAt.continuousWithinAt

/-- **Reading a ball chart in a larger ball.** If the ball of the chart `χ` lies in the image of
the ball of radius `ρ ≤ 1` of the chart `β`, then `χ = β ∘ γ` near the closed unit ball for an
oriented ball chart `γ` of `ℝ⁴` whose ball lies in the ball of radius `ρ`. -/
theorem IsBallChart.exists_factor {β χ : E4 → W} (hβ : IsBallChart o β) (hχ : IsBallChart o χ)
    {ρ : ℝ} (hρ : ρ ≤ 1) (hsub : χ '' closedBall (0 : E4) 1 ⊆ β '' ball (0 : E4) ρ) :
    ∃ γ : E4 → E4, IsBallChart stdOrientation γ ∧
      γ '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) ρ ∧
      ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), χ y = β (γ y) := by
  obtain ⟨U, hUo, hBU, hinj, hloc⟩ := hβ
  obtain ⟨V, hVo, hBV, hinjV, hlocV⟩ := hχ
  have hρU : ball (0 : E4) ρ ⊆ U :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρ)).trans hBU
  have hβloc : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ β (ball (0 : E4) ρ) :=
    fun y => (hloc y (hρU y.property)).1
  have hχloc : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ χ V := fun y => (hlocV y y.property).1
  let Φ := hβloc.partialDiffeomorphOfInjOn isOpen_ball (hinj.mono hρU)
  let Ψ := (hχloc.partialDiffeomorphOfInjOn hVo hinjV).trans Φ.symm
  let γ : E4 → E4 := fun y => Function.invFunOn β (ball (0 : E4) ρ) (χ y)
  have hsrc : Ψ.source = V ∩ χ ⁻¹' (β '' ball (0 : E4) ρ) := by
    change ((hχloc.partialDiffeomorphOfInjOn hVo hinjV).trans Φ.symm).source = _
    have h1 : Φ.symm.source = Φ.target := rfl
    rw [PartialDiffeomorph.trans_source, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source,
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn, h1,
      IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target]
  have hΨ : ∀ y, γ y = Ψ y := fun y => by
    change _ = ((hχloc.partialDiffeomorphOfInjOn hVo hinjV).trans Φ.symm) y
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply,
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn,
      ← PartialDiffeomorph.coe_toPartialEquiv_symm,
      IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_symm_apply]
  have hmem : ∀ y ∈ Ψ.source, γ y ∈ ball (0 : E4) ρ ∧ β (γ y) = χ y := fun y hy =>
    ⟨Function.invFunOn_mem (hsrc ▸ hy).2, Function.invFunOn_eq (hsrc ▸ hy).2⟩
  have hBsrc : closedBall (0 : E4) 1 ⊆ Ψ.source := fun y hy => hsrc ▸ ⟨hBV hy, hsub ⟨y, hy, rfl⟩⟩
  refine ⟨γ, ⟨Ψ.source, Ψ.open_source, hBsrc, ?_, fun y hy => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · intro y hy y' hy' h
    have h1 : χ y = χ y' := by rw [← (hmem y hy).2, ← (hmem y' hy').2, h]
    exact hinjV (hsrc ▸ hy).1 (hsrc ▸ hy').1 h1
  · exact TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := Ψ) hy fun z _ => hΨ z
  · have hγloc : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ γ y :=
      TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := Ψ) hy fun z _ => hΨ z
    refine IsOrientationPreservingAt.of_comp (g := β) (hloc _ (hρU (hmem y hy).1)).2 ?_
      (hγloc.mdifferentiableAt (by simp))
    refine isOrientationPreservingAt_congr (hlocV y (hsrc ▸ hy).1).2 ?_
    filter_upwards [Ψ.open_source.mem_nhds hy] with z hz
    exact (hmem z hz).2
  · rintro _ ⟨y, hy, rfl⟩
    exact (hmem y (hBsrc hy)).1
  · exact eventually_of_mem (Ψ.open_source.mem_nhdsSet.2 hBsrc) fun y hy => (hmem y hy).2.symm

namespace Filling

/-- The empty filling: no input balls and the empty surface. It is a filling when the boundary
condition is empty outside a compact set. -/
def empty (H : FramedLink → Type) (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4))
    (c : SurfaceData W) (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier) :
    Filling H W o c where
  n := 0
  chart i := i.elim0
  link i := i.elim0
  label i := i.elim0
  surface := SurfaceData.empty W
  isBallChart i := i.elim0
  disjoint i := i.elim0
  isFramedSurface := isFramedSurface_empty _
  collar i := i.elim0
  end_eq := hc.mono fun x hx => ⟨hx.1, by simp [SurfaceData.empty, hx.2]⟩

/-- The empty lasagna diagram of the four-ball with empty boundary link. -/
def emptyBall (H : FramedLink → Type) : BallFilling H FramedLink.empty :=
  empty H stdOrientation _ (Eventually.of_forall fun _ =>
    ⟨rfl, by simp [FramedLink.toSurfaceData, FramedLink.empty]⟩)

theorem emptyBall_isInUnitBall : (emptyBall H).IsInUnitBall :=
  ⟨fun j => j.elim0, 0, one_pos, fun _ _ => ⟨rfl, Iff.rfl⟩⟩

/-- The filling with one input ball `β`, cutting the empty link, and the empty surface. -/
def capped (c : SurfaceData W) (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier)
    {β : E4 → W} (hβ : IsBallChart o β) (w : H FramedLink.empty) : Filling H W o c where
  n := 1
  chart _ := β
  link _ := FramedLink.empty
  label _ := w
  surface := SurfaceData.empty W
  isBallChart _ := hβ
  disjoint := Subsingleton.pairwise
  isFramedSurface := isFramedSurface_empty _
  collar _ := Eventually.of_forall fun y => ⟨rfl, fun _ => by
    simp [SurfaceData.empty, FramedLink.empty]⟩
  end_eq := hc.mono fun x hx => ⟨hx.1, by simp [SurfaceData.empty, hx.2]⟩

theorem capped_updateLabel (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier)
    {β : E4 → W} (hβ : IsBallChart o β) (w w' : H FramedLink.empty) :
    (capped c hc hβ w).updateLabel (0 : Fin 1) w' = capped c hc hβ w' := by
  have : Function.update (capped c hc hβ w).label (0 : Fin 1) w' = fun _ => w' := by
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [hi]
    exact Function.update_self _ _ _
  simp only [updateLabel, this]
  rfl

/-- Substituting the empty diagram into a capped ball gives the empty filling. -/
theorem isSubst_capped_emptyBall
    (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier)
    {β : E4 → W} (hβ : IsBallChart o β) (w : H FramedLink.empty) :
    (capped c hc hβ w).IsOrderedSubst (0 : Fin 1) (emptyBall H) (empty H o c hc) := by
  have hE : IsEmpty {j : Fin (capped (H := H) c hc hβ w).n // j ≠ (0 : Fin 1)} :=
    ⟨fun j => j.property (Subsingleton.elim (α := Fin 1) _ _)⟩
  refine ⟨(@Equiv.emptySum _ (Fin 0) hE).symm, fun j => j.elim0, fun j => hE.elim j,
    fun j => j.elim0, ?_, ?_, ?_⟩
  · simp [capped, empty, emptyBall, SurfaceData.empty]
  · simp [capped, SurfaceData.empty]
  · simp [emptyBall, empty, SurfaceData.empty]

section Pullback

variable (F : Filling H W o c) {β : E4 → W} (hβ : IsBallChart o β) {ρ : ℝ} (hρ : ρ < 1)
  (hsurf : F.surface.carrier ⊆ β '' ball (0 : E4) ρ) (γ : Fin F.n → E4 → E4)
  (hγ : ∀ i, IsBallChart stdOrientation (γ i))
  (hγρ : ∀ i, γ i '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) ρ)
  (hγβ : ∀ i, ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), F.chart i y = β (γ i y))

/-- The surface of a filling inside the ball `β`, read in the chart `β`. -/
def pullbackSurface (F : Filling H W o c) (β : E4 → W) (ρ : ℝ) : SurfaceData E4 :=
  ⟨β ⁻¹' F.surface.carrier ∩ ball (0 : E4) ρ,
    fun y => if ‖y‖ < ρ then F.surface.f (β y) else 0⟩

include hβ hρ hsurf hγρ hγβ in
theorem isFramedSurface_pullbackSurface :
    IsFramedSurface (F.pullbackSurface β ρ) (⋃ i, γ i '' ball (0 : E4) 1) := by
  obtain ⟨U, hUo, hBU, hinj, hloc⟩ := hβ
  have hρU : ball (0 : E4) ρ ⊆ U := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall hρ.le)).trans hBU
  have hcont : ∀ y ∈ U, ContinuousAt β y := fun y hy => (hloc y hy).1.contMDiffAt.continuousAt
  have hmem : ∀ y ∈ U, β y ∈ F.surface.carrier → y ∈ ball (0 : E4) ρ := by
    intro y hy hyF
    obtain ⟨z, hz, hzy⟩ := hsurf hyF
    rwa [← hinj (hρU hz) hy hzy]
  have hg : ∀ y ∈ ball (0 : E4) ρ, (F.pullbackSurface β ρ).f =ᶠ[𝓝 y] F.surface.f ∘ β := by
    intro y hy
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    simp [pullbackSurface, mem_ball_zero_iff.1 hz]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (F.pullbackSurface β ρ).carrier =
        closedBall (0 : E4) ρ ∩ β ⁻¹' F.surface.carrier := by
      ext y
      simp only [pullbackSurface, mem_inter_iff, mem_preimage]
      constructor
      · exact fun h => ⟨ball_subset_closedBall h.2, h.1⟩
      · exact fun h => ⟨h.2, hmem y (hBU (closedBall_subset_closedBall hρ.le h.1)) h.2⟩
    rw [this]
    refine ContinuousOn.preimage_isClosed_of_isClosed (fun y hy => ?_) isClosed_closedBall
      F.isFramedSurface.isClosed
    exact (hcont y (hBU (closedBall_subset_closedBall hρ.le hy))).continuousWithinAt
  · rw [disjoint_left]
    rintro y ⟨hyF, -⟩ hy
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hy
    have h1 := (hγβ i).self_of_nhdsSet z (ball_subset_closedBall hz)
    exact disjoint_left.1 F.isFramedSurface.disjoint hyF
      (mem_iUnion.2 ⟨i, z, hz, h1⟩)
  · rintro y ⟨hyF, hyρ⟩
    simp [pullbackSurface, mem_ball_zero_iff.1 hyρ, F.isFramedSurface.f_eq_zero _ hyF]
  · rw [eventually_nhdsSet_iff_forall]
    rintro y ⟨hyF, hyρ⟩
    have h1 := (eventually_nhdsSet_iff_forall.1 F.isFramedSurface.smooth) (β y) hyF
    filter_upwards [(hcont y (hρU hyρ)).eventually h1, isOpen_ball.mem_nhds hyρ] with z hz hzρ
    exact (ContMDiffAt.comp z hz (hloc z (hρU hzρ)).1.contMDiffAt).congr_of_eventuallyEq
      (hg z hzρ)
  · rw [eventually_nhdsSet_iff_forall]
    rintro y ⟨hyF, hyρ⟩
    have h1 := (eventually_nhdsSet_iff_forall.1 F.isFramedSurface.zeros) (β y) hyF
    filter_upwards [(hcont y (hρU hyρ)).eventually h1, isOpen_ball.mem_nhds hyρ] with z hz hzρ h0
    have h0' : F.surface.f (β z) = 0 := by
      simpa [pullbackSurface, mem_ball_zero_iff.1 hzρ] using h0
    rcases hz h0' with h | h
    · exact .inl ⟨h, hzρ⟩
    · obtain ⟨i, w, hw, hwz⟩ := mem_iUnion.1 h
      have h1 := (hγβ i).self_of_nhdsSet w (ball_subset_closedBall hw)
      have h2 : γ i w ∈ ball (0 : E4) ρ := hγρ i ⟨w, ball_subset_closedBall hw, rfl⟩
      have h3 : γ i w = z := hinj (hρU h2) (hρU hzρ) (h1.symm.trans hwz)
      exact .inr (mem_iUnion.2 ⟨i, w, hw, h3⟩)
  · rintro y ⟨hyF, hyρ⟩
    have hF : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E2) F.surface.f (β y) :=
      (F.isFramedSurface.smooth.self_of_nhdsSet _ hyF).mdifferentiableAt (by simp)
    have hβy : MDifferentiableAt (𝓡 4) (𝓡 4) β y := (hloc y (hρU hyρ)).1.mdifferentiableAt (by simp)
    obtain ⟨e, he⟩ := (hloc y (hρU hyρ)).1.isInvertible_mfderiv (by simp)
    have h1 : mfderiv (𝓡 4) 𝓘(ℝ, E2) (F.pullbackSurface β ρ).f y =
        (mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f (β y)).comp (mfderiv (𝓡 4) (𝓡 4) β y) := by
      rw [(hg y hyρ).mfderiv_eq, mfderiv_comp y hF hβy]
      rfl
    rw [h1, ← he]
    exact (F.isFramedSurface.submersion _ hyF).comp e.surjective

include hγ hγρ hγβ in
theorem pullback_collar (i : Fin F.n) : ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1),
    (F.pullbackSurface β ρ).f (γ i y) = (F.link i).f y ∧
      (1 ≤ ‖y‖ → (γ i y ∈ (F.pullbackSurface β ρ).carrier ↔ y ∈ (F.link i).cone)) := by
  have h3 : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), γ i y ∈ ball (0 : E4) ρ := by
    obtain ⟨V, hVo, hBV, -, hloc⟩ := hγ i
    have hcont : ContinuousOn (γ i) V := fun y hy =>
      (hloc y hy).1.contMDiffAt.continuousAt.continuousWithinAt
    have hopen : IsOpen (V ∩ γ i ⁻¹' ball (0 : E4) ρ) :=
      hcont.isOpen_inter_preimage hVo isOpen_ball
    have hsub : closedBall (0 : E4) 1 ⊆ V ∩ γ i ⁻¹' ball (0 : E4) ρ :=
      fun y hy => ⟨hBV hy, hγρ i ⟨y, hy, rfl⟩⟩
    exact eventually_of_mem (hopen.mem_nhdsSet.2 hsub) fun y hy => hy.2
  filter_upwards [F.collar i, (hγβ i).filter_mono (nhdsSet_mono sphere_subset_closedBall),
    h3.filter_mono (nhdsSet_mono sphere_subset_closedBall)] with y hy hc hd
  have hd' := mem_ball_zero_iff.1 hd
  constructor
  · change (if ‖γ i y‖ < ρ then F.surface.f (β (γ i y)) else 0) = (F.link i).f y
    rw [ite_eq_left hd', ← hc]
    exact hy.1
  · intro h1
    change γ i y ∈ β ⁻¹' F.surface.carrier ∩ ball (0 : E4) ρ ↔ y ∈ (F.link i).cone
    rw [mem_inter_iff, mem_preimage, ← hc]
    exact (and_iff_left hd).trans (hy.2 h1)

/-- **A filling inside a ball, read in the chart of the ball**: a lasagna diagram of the
four-ball with empty boundary link. -/
def pullback : BallFilling H FramedLink.empty where
  n := F.n
  chart := γ
  link := F.link
  label := F.label
  surface := F.pullbackSurface β ρ
  isBallChart := hγ
  disjoint i j hij := by
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
    have h1 := (hγβ i).self_of_nhdsSet y hy
    have h2 := (hγβ j).self_of_nhdsSet y' hy'
    exact disjoint_left.1 (F.disjoint hij) ⟨y, hy, rfl⟩ ⟨y', hy', by rw [h1, h2, h]⟩
  isFramedSurface := F.isFramedSurface_pullbackSurface hβ hρ hsurf γ hγρ hγβ
  collar i := F.pullback_collar γ hγ hγρ hγβ i
  end_eq := by
    filter_upwards [(isCompact_closedBall (0 : E4) 1).compl_mem_cocompact] with y hy
    have hy' : ¬ ‖y‖ < ρ := by
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
      exact not_lt.2 (hρ.le.trans hy.le)
    simp [pullbackSurface, FramedLink.toSurfaceData, FramedLink.empty, hy']

theorem pullback_isInUnitBall :
    (F.pullback hβ hρ hsurf γ hγ hγρ hγβ).IsInUnitBall :=
  ⟨fun j => (hγρ j).trans (ball_subset_ball hρ.le), ρ, hρ, fun y hy => by
    have hy' : ¬ ‖y‖ < ρ := not_lt.2 hy
    simp [pullback, pullbackSurface, FramedLink.empty, hy']⟩

/-- **A filling inside a ball is a substitution into the capped ball.** -/
theorem isSubst_capped_pullback
    (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier) (w : H FramedLink.empty) :
    (capped c hc hβ w).IsOrderedSubst (0 : Fin 1) (F.pullback hβ hρ hsurf γ hγ hγρ hγβ) F := by
  have hE : IsEmpty {j : Fin (capped (H := H) c hc hβ w).n // j ≠ (0 : Fin 1)} :=
    ⟨fun j => j.property (Subsingleton.elim (α := Fin 1) _ _)⟩
  refine ⟨(@Equiv.emptySum _ (Fin F.n) hE).symm, ?_, fun j => hE.elim j,
    fun j => ⟨rfl, hγβ j⟩, ?_, ?_, ?_⟩
  · intro a b hab
    change 0 * (F.n + 1) + a.val < 0 * (F.n + 1) + b.val
    simpa using hab
  · ext x
    simp only [capped, SurfaceData.empty, empty_union, pullback, pullbackSurface, mem_image,
      mem_inter_iff, mem_preimage]
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := hsurf hx
      exact ⟨z, ⟨⟨hx, hz⟩, ball_subset_closedBall (ball_subset_ball hρ.le hz)⟩, rfl⟩
    · rintro ⟨z, ⟨⟨hz, -⟩, -⟩, rfl⟩
      exact hz
  · simp [capped, SurfaceData.empty]
  · refine mem_of_superset (isOpen_ball.mem_nhdsSet.2 fun y hy => hy.1.2) fun y hy => ?_
    simp [capped, pullback, pullbackSurface, mem_ball_zero_iff.1 hy]

end Pullback

end Filling

namespace Skein

variable {k : Type} [CommRing k] {A : LasagnaAlgebra k}

/-- **A filling inside a ball is a multiple of the empty filling** (X l.62-64: it "lies in a
ball and evaluates to a multiple of the empty surface"). The hypothesis on `A` is that the link
homology of the empty link is spanned by the evaluation of the empty diagram. -/
theorem exists_mk_eq_smul_mk_empty
    (hA : ∀ v : A.H FramedLink.empty, ∃ a : k, v = a • A.ev (Filling.emptyBall A.H))
    (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier)
    (F : Filling A.H W o c) {β : E4 → W} (hβ : IsBallChart o β) {ρ : ℝ} (hρ : ρ < 1)
    (hsurf : F.surface.carrier ⊆ β '' ball (0 : E4) ρ)
    (hballs : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ β '' ball (0 : E4) ρ) :
    ∃ a : k, mk F = a • mk (Filling.empty A.H o c hc) := by
  choose γ hγ hγρ hγβ using fun i => hβ.exists_factor (F.isBallChart i) hρ.le (hballs i)
  obtain ⟨a, ha⟩ := hA (A.ev (F.pullback hβ hρ hsurf γ hγ hγρ hγβ))
  have h1 : mk (Filling.capped c hc hβ (A.ev (F.pullback hβ hρ hsurf γ hγ hγρ hγβ))) = mk F :=
    mk_eq_of_isSubst (F.pullback_isInUnitBall hβ hρ hsurf γ hγ hγρ hγβ)
      (F.isSubst_capped_pullback hβ hρ hsurf γ hγ hγρ hγβ hc _) rfl
  have h2 : mk (Filling.capped c hc hβ (A.ev (Filling.emptyBall A.H))) =
      mk (Filling.empty A.H o c hc) :=
    mk_eq_of_isSubst Filling.emptyBall_isInUnitBall
      (Filling.isSubst_capped_emptyBall hc hβ _) rfl
  have h3 : mk (Filling.capped c hc hβ (a • A.ev (Filling.emptyBall A.H))) =
      a • mk (Filling.capped c hc hβ (A.ev (Filling.emptyBall A.H))) := by
    have e : ∀ u : A.H FramedLink.empty, mk (A := A) (Filling.capped c hc hβ u) =
        mk ((Filling.capped c hc hβ (A.ev (Filling.emptyBall A.H))).updateLabel (0 : Fin 1) u) :=
      fun u => by rw [Filling.capped_updateLabel]
    rw [e (a • A.ev (Filling.emptyBall A.H)), e (A.ev (Filling.emptyBall A.H))]
    exact mk_updateLabel_smul _ _ _ _
  exact ⟨a, by rw [← h1, ha, h3, h2]⟩

end Skein

end ExoticS4
