/-
Relative ball movie targets on the existing filling geometry (F l.582-601).
-/
module

public import ExoticS4.Lib.Movie.Contracts
public import ExoticS4.Lib.Movie.Geometric
public import ExoticS4.Lib.Movie.RelativeTube
import ExoticS4.Lib.Movie.InputDefining
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Relative ball movie obligations

These are propositions to prove for a supplied geometric movie language, not a
construction of that language or a list of Carter-Saito templates. The GM.1/K.4
language must retain oriented endpoints and framing corrections; no new event enum
is introduced here. Both `step` and `localStep` must be independently defined by
templates, rather than by isotopy of their realizations.

The restriction puts the protected-collar condition on every intermediate movie in
the finite relation closure. Soundness asks for a motion in the same specified ball,
fixing the protected open set throughout; it does not merely assert unrestricted
isotopy of the endpoints. The labelled charts and defining germs move together by
`RealizesMotion`. Relative genericity is allowed to require the supplied collar data
to be generic already, via `admissible`. For the choice of charts along an
unrestricted fragmented comparison see `BallMovieAtlas`.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set Filter Metric
open scoped Manifold ContDiff Topology

universe u v

namespace Syntax

/-- Restrict both geometry and presentations before taking relation closure.
The two additional predicates record geometric collar realization and the local
template with its exterior; neither is supplied by this definition (F l.587-601). -/
def relativeRestriction {G : Type u} (S : Syntax.{u, v} G)
    (admissible : G → Prop) (adapted : S.Presentation → Prop)
    (representsRel : S.Presentation → G → Prop)
    (localStep : S.Presentation → S.Presentation → Prop) :
    Syntax {g : G // admissible g} where
  Presentation := {m : S.Presentation // adapted m}
  represents m g := S.represents m.val g.val ∧ representsRel m.val g.val
  step m n := S.step m.val n.val ∧ localStep m.val n.val

end Syntax

/-- The prescribed radial collar is a regular local defining equation at its
input boundary. Only the actual link germ and the oriented ball chart enter
this check (F l.590–598). -/
theorem framedAt_of_radial_input {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W] {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {S : SurfaceData W} {β : E4 → W} {L : FramedLink} {hole : Set W}
    (hclosed : IsClosed S.carrier) (hdisj : Disjoint S.carrier hole)
    (hball : β '' Metric.ball 0 1 ⊆ hole) (hβ : IsBallChart o β)
    (hcollar : RadialCollar.IsRadialGerm S β L)
    {y : E4} (hy : y ∈ Metric.sphere 0 1) :
    FramedAt S hole (β y) := by
  refine ⟨hclosed.isOpen_compl.mem_nhds, fun hx => ?_⟩
  have hrad := eventually_nhdsSet_iff_forall.mp hcollar y hy
  have hycone : y ∈ L.cone :=
    (hrad.self_of_nhds.2 (mem_sphere_zero_iff_norm.mp hy).ge).mp hx
  obtain ⟨Φ, hΦ, hEq⟩ := exists_inputPartialDiffeomorph hβ
  have hyΦ : y ∈ Φ.source := hΦ (Metric.sphere_subset_closedBall hy)
  have hsrc : ∀ᶠ z in 𝓝 y, z ∈ Φ.source := Φ.open_source.mem_nhds hyΦ
  have hEq' : ∀ᶠ z in 𝓝 y, Φ z = β z := hsrc.mono fun _ hz => hEq hz
  have hnormal : S.f ∘ Φ =ᶠ[𝓝 y] L.f :=
    (hEq'.and hrad).mono fun z hz => (congrArg S.f hz.1).trans hz.2.1
  have hlocal (z : E4) (hz : z ∈ Φ.source) :
      IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Φ z :=
    TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := Φ) hz (fun _ _ => rfl)
  have hreg' : TauCeti.IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) (S.f ∘ Φ) y :=
    TauCeti.isRegularPoint_iff_surjective_fderiv.mpr
      ((show fderiv ℝ L.f y = fderiv ℝ (S.f ∘ Φ) y from hnormal.symm.fderiv_eq) ▸
        L.submersion y hycone)
  have hreg := (hlocal y hyΦ).isRegularPoint_comp_iff (by simp) |>.mp hreg'
  refine ⟨Set.disjoint_left.mp hdisj hx, hrad.self_of_nhds.1.trans (L.f_eq_zero y hycone),
    TauCeti.isRegularPoint_iff.mp ((hEq hyΦ) ▸ hreg), ?_⟩
  have hLnear := (L.smooth.and L.zeros).filter_mono (nhds_le_nhdsSet hycone)
  have hnear : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ S.f (Φ z) ∧
      (S.f (Φ z) = 0 → Φ z ∈ S.carrier ∨ Φ z ∈ hole) := by
    filter_upwards [Φ.open_source.mem_nhds hyΦ, hnormal.eventually_nhds, hnormal,
      hEq', hrad, hLnear] with z hz hne hn he hp hL
    refine ⟨((hlocal z hz).contMDiffAt_comp_iff le_rfl).mp
      (hL.1.contMDiffAt.congr_of_eventuallyEq hne), fun hzero => ?_⟩
    have hzcone := hL.2 (hn.symm.trans hzero)
    by_cases hradial : 1 ≤ ‖z‖
    · exact Or.inl (he.symm ▸ (hp.2 hradial).mpr hzcone)
    · exact Or.inr (he.symm ▸ hball ⟨z, mem_ball_zero_iff.mpr (lt_of_not_ge hradial), rfl⟩)
  have hmap : Filter.map Φ (𝓝 y) = 𝓝 (Φ y) := Φ.toOpenPartialHomeomorph.map_nhds_eq hyΦ
  rw [← hEq hyΦ, ← hmap]
  exact Filter.eventually_map.mpr hnear

/-- A framed sheet in the Euclidean ball model supplies the filling geometry for
the ball movie contracts. An embedded interior and the local regular collar
models cover the closed carrier. The tubular coordinates on the interior and
a defining equation through the collars are constructed here with the
specified framing and full protected collar equation (F l.582–598). -/
private theorem exists_labelledBallFilling_of_framedSheet {B : Type} [TopologicalSpace B]
    [ChartedSpace (Fin 2 → ℝ) B] [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ B]
    {q : B → E4} (hB : IsEmpty B ∨ Nonempty B)
    (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    {A : B → E4 →L[ℝ] E2}
    (hA : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E4 →L[ℝ] E2) ∞ A)
    (hAtan : ∀ b, (A b).comp (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) q b) = 0)
    (hAsurj : ∀ b, Function.Surjective (A b))
    {O V K : Set E4} (hO : IsOpen O) (hqO : range q ⊆ O)
    (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V) {P : E4 → E2}
    (hP : ContDiffOn ℝ ∞ P (O ∩ V))
    (hPA : ∀ b, q b ∈ V → P (q b) = 0 ∧ fderiv ℝ P (q b) = A b)
    {H : FramedLink → Type} {L : FramedLink}
    (n : ℕ) (chart : Fin n → E4 → E4) (link : Fin n → FramedLink) (label : ∀ i, H (link i))
    (hchart : ∀ i, IsBallChart stdOrientation (chart i))
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => chart i '' Metric.closedBall 0 1))
    {carrier : Set E4} (hclosed : IsClosed carrier)
    (hmiss : Disjoint carrier (⋃ i, chart i '' Metric.ball 0 1))
    (hinner : range q \ ⋃ i, chart i '' Metric.ball 0 1 ⊆ carrier)
    (hboundary : carrier \ range q ⊆ ⋃ i, chart i '' Metric.sphere 0 1)
    (hKchart : ∀ i, chart i '' Metric.sphere 0 1 ⊆ K)
    (hcollar : ∀ i, RadialCollar.IsRadialGerm
      (⟨carrier, P⟩ : SurfaceData E4) (chart i) (link i))
    (hend : ∀ᶠ x in cocompact E4, x ∈ K ∧ P x = L.f x ∧
      (x ∈ carrier ↔ x ∈ L.cone)) :
    ∃ F : BallFilling H L, F.surface.carrier = carrier ∧
      (∀ b, fderiv ℝ F.surface.f (q b) = A b) ∧
      (F.surface.f =ᶠ[𝓝ˢ K] P) ∧
      Nonempty (RegularContinuation F.surface (⋃ i, F.chart i '' ball 0 1)) ∧
      ∃ e : Fin n ≃ Fin F.n, ∀ i,
        F.chart (e i) = chart i ∧ F.tag (e i) = ⟨link i, label i⟩ := by
  have hprotected (x : E4) (hx : x ∈ carrier \ range q) :
      x ∈ K ∧ FramedAt (⟨carrier, P⟩ : SurfaceData E4) (⋃ i, chart i '' Metric.ball 0 1) x := by
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp (hboundary hx)
    exact ⟨hKchart i ⟨y, hy, rfl⟩,
      framedAt_of_radial_input hclosed hmiss (subset_iUnion (fun i => chart i '' Metric.ball 0 1) i)
        (hchart i) (hcollar i) hy⟩
  cases hB with
  | inl h =>
    let S : SurfaceData E4 := ⟨carrier, P⟩
    have hS : IsFramedSurface S (⋃ i, chart i '' ball 0 1) :=
      isFramedSurface_of_framedAt fun x =>
        ⟨hclosed.isOpen_compl.mem_nhds, fun hx =>
          (hprotected x ⟨hx, fun ⟨b, _⟩ => h.false b⟩).2.valid hx⟩
    let F : BallFilling H L :=
      ⟨n, chart, link, label, S, hchart, hdisjoint, hS, hcollar, hend.mono fun _ hx => hx.2⟩
    exact ⟨F, rfl, fun b => h.false b |>.elim, EventuallyEq.rfl,
      exists_regularContinuation hS, Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩
  | inr h =>
    let := h
    obtain ⟨T⟩ := exists_relativeFramedTube hq hA hAtan hAsurj hO hqO hV hK hKV hP hPA
    let F := T.toBallFilling n chart link label hchart hdisjoint hclosed hmiss hinner hAsurj
      hprotected hKchart hcollar hend
    exact ⟨F, rfl, T.framing, T.collar, exists_regularContinuation F.isFramedSurface,
      Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩

/-- The Euclidean converse with independently prescribed normal covectors
and a compatible full collar equation (F l.582–598). -/
theorem exists_ballFilling_of_framedSheet {B : Type} [TopologicalSpace B]
    [ChartedSpace (Fin 2 → ℝ) B] [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ B] [Nonempty B]
    {q : B → E4} (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    {A : B → E4 →L[ℝ] E2}
    (hA : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E4 →L[ℝ] E2) ∞ A)
    (hAtan : ∀ b, (A b).comp (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) q b) = 0)
    (hAsurj : ∀ b, Function.Surjective (A b))
    {O V K : Set E4} (hO : IsOpen O) (hqO : range q ⊆ O)
    (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V) {P : E4 → E2}
    (hP : ContDiffOn ℝ ∞ P (O ∩ V))
    (hPA : ∀ b, q b ∈ V → P (q b) = 0 ∧ fderiv ℝ P (q b) = A b)
    {H : FramedLink → Type} {L : FramedLink}
    (n : ℕ) (chart : Fin n → E4 → E4) (link : Fin n → FramedLink) (label : ∀ i, H (link i))
    (hchart : ∀ i, IsBallChart stdOrientation (chart i))
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => chart i '' Metric.closedBall 0 1))
    {carrier : Set E4} (hclosed : IsClosed carrier)
    (hmiss : Disjoint carrier (⋃ i, chart i '' Metric.ball 0 1))
    (hinner : range q \ ⋃ i, chart i '' Metric.ball 0 1 ⊆ carrier)
    (hboundary : carrier \ range q ⊆ ⋃ i, chart i '' Metric.sphere 0 1)
    (hKchart : ∀ i, chart i '' Metric.sphere 0 1 ⊆ K)
    (hcollar : ∀ i, RadialCollar.IsRadialGerm
      (⟨carrier, P⟩ : SurfaceData E4) (chart i) (link i))
    (hend : ∀ᶠ x in cocompact E4, x ∈ K ∧ P x = L.f x ∧
      (x ∈ carrier ↔ x ∈ L.cone)) :
    ∃ F : BallFilling H L, F.surface.carrier = carrier ∧
      (∀ b, fderiv ℝ F.surface.f (q b) = A b) ∧
      (F.surface.f =ᶠ[𝓝ˢ K] P) ∧
      Nonempty (RegularContinuation F.surface (⋃ i, F.chart i '' ball 0 1)) := by
  obtain ⟨F, hcarrier, hframe, hEq, hcont, _⟩ := exists_labelledBallFilling_of_framedSheet
    (Or.inr inferInstance) hq hA hAtan hAsurj hO hqO hV hK hKV hP hPA
    n chart link label hchart hdisjoint hclosed
    hmiss hinner hboundary hKchart hcollar hend
  exact ⟨F, hcarrier, hframe, hEq, hcont⟩

/-- Realize a Euclidean ball sheet whose interior and protected collars
carry compatible ambient defining maps (F l.582–601, 698–713).
For a common map the overlap agreement is reflexive. For pasted maps it is
the equality on the open overlap. In both cases the ordered covectors and
the compatibility of the collar differential are derived from the maps.
The input charts, dependent tags and full protected germ are retained. -/
theorem exists_ballFilling_of_normalMap {B : Type} [TopologicalSpace B]
    [ChartedSpace (Fin 2 → ℝ) B] [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ B]
    {q : B → E4} (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    {O V K : Set E4} (hO : IsOpen O) (hqO : range q ⊆ O)
    {N : E4 → E2} (hN : ContDiffOn ℝ ∞ N O)
    (hzero : ∀ b, N (q b) = 0) (hrank : ∀ b, Function.Surjective (fderiv ℝ N (q b)))
    (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V)
    {P : E4 → E2} (hEq : EqOn N P (O ∩ V))
    {H : FramedLink → Type} {L : FramedLink} {n : ℕ}
    (balls : Fin n → PastingBall H (W := E4) stdOrientation)
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => (balls i).closedBall))
    {carrier : Set E4} (hclosed : IsClosed carrier)
    (hmiss : Disjoint carrier (⋃ i, (balls i).openBall))
    (hinner : range q \ ⋃ i, (balls i).openBall ⊆ carrier)
    (hboundary : carrier \ range q ⊆ ⋃ i, (balls i).chart '' Metric.sphere 0 1)
    (hKchart : ∀ i, (balls i).chart '' Metric.sphere 0 1 ⊆ K)
    (hcollar : ∀ i, (balls i).CollaredBy ⟨carrier, P⟩)
    (hend : ∀ᶠ x in cocompact E4, x ∈ K ∧ P x = L.f x ∧
      (x ∈ carrier ↔ x ∈ L.cone)) :
    ∃ F : BallFilling H L, F.surface.carrier = carrier ∧
      (∀ b, fderiv ℝ F.surface.f (q b) = fderiv ℝ N (q b)) ∧
      (F.surface.f =ᶠ[𝓝ˢ K] P) ∧
      Nonempty (RegularContinuation F.surface (⋃ i, F.chart i '' ball 0 1)) ∧
      ∃ e : Fin n ≃ Fin F.n, ∀ i,
        F.chart (e i) = (balls i).chart ∧ F.tag (e i) = ⟨(balls i).link, (balls i).label⟩ := by
  have hsmooth : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E4 →L[ℝ] E2) ∞
      (fun b => fderiv ℝ N (q b)) :=
    ((hN.fderiv_of_isOpen hO (m := ∞) (by simp)).contMDiffOn).comp_contMDiff
      hq.contMDiff (fun b => hqO (mem_range_self b))
  have htan (b : B) :
      (fderiv ℝ N (q b)).comp (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) q b) = 0 := by
    have hNq := (hN.contDiffAt (hO.mem_nhds (hqO (mem_range_self b)))).contMDiffAt
    have hconst : N ∘ q = fun _ : B => (0 : E2) := funext hzero
    have hchain := mvfderiv_comp b (hNq.mdifferentiableAt (by simp))
      (hq.contMDiff.mdifferentiable (by simp) b)
    rw [hconst, mvfderiv_const, mvfderiv_eq_fderiv] at hchain
    exact hchain.symm
  have hP : ContDiffOn ℝ ∞ P (O ∩ V) :=
    hN.congr_mono (fun x hx => (hEq hx).symm) inter_subset_left
  have hPA (b : B) (hb : q b ∈ V) : P (q b) = 0 ∧ fderiv ℝ P (q b) = fderiv ℝ N (q b) :=
    let hnear : ∀ᶠ x in 𝓝 (q b), x ∈ O ∩ V :=
      (hO.inter hV).mem_nhds ⟨hqO (mem_range_self b), hb⟩
    let h : N =ᶠ[𝓝 (q b)] P := hnear.mono fun _ hx => hEq hx
    ⟨h.eq_of_nhds.symm.trans (hzero b), h.fderiv_eq.symm⟩
  exact exists_labelledBallFilling_of_framedSheet (isEmpty_or_nonempty B)
    hq hsmooth htan hrank hO hqO hV hK hKV hP hPA
    n (fun i => (balls i).chart) (fun i => (balls i).link) (fun i => (balls i).label)
    (fun i => (balls i).isBallChart) hdisjoint hclosed hmiss hinner hboundary hKchart hcollar hend

variable {X : Type} [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) X (Fin 4)}
  {c : SurfaceData X}

/-- F l.587-601: one specified smooth filling motion fixes the exterior of `β`
and the protected set at every time. Labels and full framed germs are retained.
The ball-chart hypothesis is imposed in `BallMovieTargets`, not inferred here. -/
def RelativeBallIsotopic (β : E4 → X) (collars : Set X)
    (F G : Filling H X o c) : Prop :=
  ∃ (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (e : Fin F.n ≃ Fin G.n),
    RealizesMotion F G Φ e ∧
      (∀ t, ∀ x ∉ β '' Metric.ball (0 : E4) 1, Φ (t, x) = x) ∧
      ∀ t, ∀ x ∈ collars, Φ (t, x) = x

/-- F l.589–598. Reuse the very same relative motion in larger reading
coordinates, protecting any subset of its original collars. Only the ball
images enter the support test, so an oriented reparametrization of the same
ball also preserves the motion. Admissibility of its flag is a separate input. -/
theorem RelativeBallIsotopic.of_ball_subset {β γ : E4 → X} {U V : Set X}
    {F G : Filling H X o c} (h : RelativeBallIsotopic β U F G)
    (hball : β '' ball (0 : E4) 1 ⊆ γ '' ball 0 1) (hcollar : V ⊆ U) :
    RelativeBallIsotopic γ V F G :=
  let ⟨Φ, e, hm, hext, hfix⟩ := h
  ⟨Φ, e, hm, fun t x hx => hext t x (fun hβ => hx (hball hβ)),
    fun t x hx => hfix t x (hcollar hx)⟩

/-- F l.587–601 and T4: a relative comparison retains the carrier on the
closure of the protected collar and throughout the fixed exterior. -/
theorem RelativeBallIsotopic.carrier_inter_protected [T2Space X]
    {β : E4 → X} {collars : Set X}
    {F G : Filling H X o c} (h : RelativeBallIsotopic β collars F G) :
    G.surface.carrier ∩ ((β '' Metric.ball (0 : E4) 1)ᶜ ∪ closure collars) =
      F.surface.carrier ∩ ((β '' Metric.ball (0 : E4) 1)ᶜ ∪ closure collars) := by
  obtain ⟨Φ, e, hMotion, hExterior, hCollars⟩ := h
  let protectedSet := (β '' Metric.ball (0 : E4) 1)ᶜ ∪ closure collars
  have hCollarFinal : Set.EqOn Φ.final id collars :=
    fun x hx => (Φ.final_apply x).trans (hCollars 1 x hx)
  have hFixed : Set.EqOn Φ.final id protectedSet :=
    fun x hx => hx.elim
      (fun hx' => (Φ.final_apply x).trans (hExterior 1 x hx'))
      (fun hx' => hCollarFinal.closure Φ.final.continuous continuous_id hx')
  have hCarrier : G.surface.carrier = Φ.final '' F.surface.carrier := hMotion.2.2.2.1
  exact Set.ext fun x =>
    ⟨fun ⟨hx, hP⟩ =>
      let ⟨y, hy, hyx⟩ := hCarrier ▸ hx
      ⟨Φ.final.injective (hyx.trans (hFixed hP).symm) ▸ hy, hP⟩,
    fun ⟨hx, hP⟩ => ⟨hCarrier.symm ▸ ⟨x, hx, hFixed hP⟩, hP⟩⟩

/-- Forgetting the support constraint gives the project's existing filling isotopy. -/
theorem RelativeBallIsotopic.isotopic {β : E4 → X} {collars : Set X}
    {F G : Filling H X o c} (h : RelativeBallIsotopic β collars F G) : F.Isotopic G :=
  h.elim fun Φ hΦ => hΦ.elim fun e he => ⟨Φ, e, he.1⟩

/-- The stationary case of coherence keeps the same carrier and the full
defining and input-chart germs, with labels matched by their indices
(F l.596–601). It fixes any chosen exterior and collars. -/
theorem RelativeBallIsotopic.of_sameGerm {β : E4 → X} {collars : Set X}
    {F G : Filling H X o c} (e : Fin F.n ≃ Fin G.n)
    (htag : ∀ i, G.tag (e i) = F.tag i)
    (hchart : ∀ i, G.chart (e i) =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i)
    (hS : F.surface.SameGerm G.surface) : RelativeBallIsotopic β collars F G :=
  ⟨TauCeti.Diffeotopy.refl (𝓡 4) ∞ X, e,
    ⟨⟨∅, isCompact_empty, fun t x _ => TauCeti.Diffeotopy.refl_apply (t, x)⟩, htag,
      by simpa [Filter.EventuallyEq] using hchart,
      by simpa using hS.1.symm,
      by simpa [Filter.EventuallyEq] using hS.2.symm⟩,
    fun t x _ => TauCeti.Diffeotopy.refl_apply (t, x),
    fun t x _ => TauCeti.Diffeotopy.refl_apply (t, x)⟩

/-- F l.587-601: a relative motion in a specified oriented chart is one of the
existing geometric ball-supported comparisons, before any syntactic completeness. -/
theorem RelativeBallIsotopic.ballSupportedChange {β : E4 → X} {collars : Set X}
    (hβ : IsBallChart o β) {F G : Filling H X o c}
    (h : RelativeBallIsotopic β collars F G) : BallSupportedChange F G :=
  h.elim fun Φ hΦ => hΦ.elim fun e he => ⟨β, hβ, Φ, e, he.1, he.2.1⟩

/-- The precise relative GM.2/GM.3 statement envelope for a supplied language.
`presents` is existence, `complete` is finite local generation, and `sound` is
geometric validity of each template. `realizes` prevents unrealizable intermediate
syntax from making soundness vacuous; `coherent` handles multiple realizations of
the same movie, including the reflexive case of relation closure.
No inhabitant of this structure is asserted.

`representsRel` must certify the actual chosen exterior/collar data, and `localStep`
must enumerate the oriented/framed relative templates, reparametrizations,
subdivisions, planar-isotopy/support relations and distant exchanges. A scalar
Cerf theorem alone supplies none of these projected-surface templates (F l.599-601). -/
structure BallMovieTargets (S : Syntax (Filling H X o c))
    (admissible : Filling H X o c → Prop) (adapted : S.Presentation → Prop)
    (representsRel : S.Presentation → Filling H X o c → Prop)
    (localStep : S.Presentation → S.Presentation → Prop)
    (β : {β : E4 → X // IsBallChart o β}) (collars : TopologicalSpace.Opens X) : Prop where
  /-- Relative presentation of every admissible filling, not just a chosen torus. -/
  presents : (S.relativeRestriction admissible adapted representsRel localStep).Presents
  /-- Every adapted presentation has an admissible geometric realization. -/
  realizes : ∀ m, ∃ F,
    (S.relativeRestriction admissible adapted representsRel localStep).represents m F
  /-- Two realizations of the same movie agree up to the required relative motion. -/
  coherent : ∀ m F G,
    (S.relativeRestriction admissible adapted representsRel localStep).represents m F →
    (S.relativeRestriction admissible adapted representsRel localStep).represents m G →
      RelativeBallIsotopic β.val collars F.val G.val
  /-- All intermediate presentations retain the fixed exterior and collars. -/
  complete : (S.relativeRestriction admissible adapted representsRel localStep).Complete
    (fun F G => RelativeBallIsotopic β.val collars F.val G.val)
  /-- Each generating comparison is realized in the specified ball, rel collars. -/
  sound : (S.relativeRestriction admissible adapted representsRel localStep).Sound
    (fun F G => RelativeBallIsotopic β.val collars F.val G.val)

end ExoticS4.Movie
