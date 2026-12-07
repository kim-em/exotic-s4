module

public import ExoticS4.Lib.Annular.ProductGermExterior
public import ExoticS4.Lib.Annular.FramedExteriorTransport
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import TauCeti.Topology.Homotopy.HurewiczFibration.Numerable

/-!
# Local products for the positive exterior

Transport in a section of the enlarged input charts moves the sphere, the
closed complement and both frame representatives. The chamber can be in the
cut-open ambient manifold. No diffeomorphism group action on tangles is needed.
-/

@[expose] public noncomputable section

open Set Function Manifold TauCeti Filter
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular.ExteriorProductProfile

local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : V₃) 1

variable {K N : Type} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ V₃ K} [IsManifold J ∞ N]
  {n : ℕ} {U : InteriorInputRegion J N} {ι : Type}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
  (q : ExteriorProductProfile n U ι)
  {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M] (source : SourceCollars I M ι)

local notation "Balls" => PositiveInputConfiguration n U.chamber disc ambient
local notation "Ext" => q.Exterior (disc := disc) (ambient := ambient) source

/-- The union of all parametrized copies of a subset of the standard input ball. -/
def inputImages (b : Balls) (A : Set D₃) : Set N := ⋃ k, b.val k '' A

/-- The fibre in the enlarged-chart presentation of F l.317–324. -/
abbrev Fiber (b : Balls) := FramedExterior source (q.markings b)
  (inputImages b {z | ‖(z : V₃)‖ < 1/2})ᶜ
  (J.boundary N ∪ inputImages b {z | ‖(z : V₃)‖ = 1/2})

variable {q source}
variable {b b' : PositiveInputConfiguration n U.chamber disc ambient} (φ : N ≃ₘ⟮J, J⟯ N)

/-- Carrying the full input charts preserves membership in every input shell. -/
theorem mem_inputImages (carry : ∀ (k : Fin n) (x : D₃), φ (b.val k x) = b'.val k x)
    (A : Set D₃) (x : N) : φ x ∈ inputImages b' A ↔ x ∈ inputImages b A := by
  simp only [inputImages, mem_iUnion, mem_image]
  constructor
  · rintro ⟨i, z, hz, he⟩
    exact ⟨i, z, hz, φ.injective ((carry i z).trans he)⟩
  · rintro ⟨i, z, hz, rfl⟩
    exact ⟨i, z, hz, (carry i z).symm⟩

/-- F l.391–398. On the actual product profiles the germ hypothesis is automatic. -/
theorem carries_markings (carry : ∀ (k : Fin n) (x : D₃), φ (b.val k x) = b'.val k x)
    (fixes : ∀ x ∉ U.chamber, φ x = x) :
    CarriesCollars φ (q.markings b) (q.markings b') := fun i =>
  Eventually.of_forall fun t => ⟨congrArg (fun g : C^∞⟮
    (𝓘(ℝ, Fin 2 → ℝ)).prod (𝓡∂ 1), (Fin 2 → ℝ) × unitInterval; J, N⟯ => g (0,t))
      (q.chart_motion φ carry fixes i), fun j => q.frame_motion φ carry fixes i j t⟩

/-- F l.392–393, 397–398. Exact transport of the positive fibre along a
supported motion of enlarged charts, including the case of empty fibres. -/
def inputFiberTransport (carry : ∀ (k : Fin n) (x : D₃), φ (b.val k x) = b'.val k x)
    (fixes : ∀ x ∉ U.chamber, φ x = x) : q.Fiber source b ≃ₜ q.Fiber source b' :=
  framedExteriorHomeomorph φ (carries_markings φ carry fixes)
    (fun x => not_congr (mem_inputImages φ carry _ x))
    (fun x => or_congr (φ.isLocalDiffeomorph x |>.isBoundaryPoint_iff (by simp)).symm
      (mem_inputImages φ carry _ x))

/-- Joint continuity of transport on Whitney maps follows from composition as
soon as the ambient map and its tangent lift vary in the smooth topology. -/
theorem continuous_push_family {A : Type*} [TopologicalSpace A] (s : A → N ≃ₘ⟮J, J⟯ N)
    (hs : Continuous (fun a => (s a).toContMDiffMap))
    (ht : Continuous (fun a => exteriorTangentMap (s a))) :
    Continuous (fun a : A × FramedCurveMaps I J M N => pushFramedCurve (s a.1) a.2) := by
  apply Continuous.prodMk
  · exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      ((hs.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  · apply continuous_pi
    intro j
    exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      ((ht.comp continuous_fst).prodMk ((continuous_apply j).comp
        (continuous_snd.comp continuous_snd)))

variable (q source)

/-- F l.391–398. A continuous section of enlarged charts, with continuous
tangent lifts in both directions, trivializes the prescribed positive exterior. -/
def sectionProduct (b : Balls) (W : TopologicalSpace.Opens Balls)
    (s : W → N ≃ₘ⟮J, J⟯ N)
    (carry : ∀ (z : W) (k : Fin n) (x : D₃), s z (b.val k x) = z.val.val k x)
    (fixes : ∀ (z : W) x, x ∉ U.chamber → s z x = x)
    (hs : Continuous (fun z => (s z).toContMDiffMap))
    (ht : Continuous (fun z => exteriorTangentMap (s z)))
    (hsi : Continuous (fun z => (s z).symm.toContMDiffMap))
    (hti : Continuous (fun z => exteriorTangentMap (s z).symm)) :
    {a : Ext // a.val.1 ∈ W} ≃ₜ W × q.Fiber source b := by
  let F (z : W) := inputFiberTransport (q := q) (source := source) (s z) (carry z) (fixes z)
  let base : C({a : Ext // a.val.1 ∈ W}, W) :=
    ⟨fun a => ⟨a.val.val.1, a.property⟩,
      ((continuous_fst.comp continuous_subtypeVal).comp continuous_subtypeVal).subtype_mk _⟩
  let fwd (a : {a : Ext // a.val.1 ∈ W}) : W × q.Fiber source b :=
    (base a, (F (base a)).symm ⟨a.val.val.2, a.val.property⟩)
  let back (p : W × q.Fiber source b) : {a : Ext // a.val.1 ∈ W} :=
    ⟨⟨(p.1.val, (F p.1 p.2).val), (F p.1 p.2).property⟩, p.1.property⟩
  refine ⟨⟨fwd, back, ?_, ?_⟩, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    exact congrArg Subtype.val ((F (base a)).apply_symm_apply ⟨a.val.val.2, a.val.property⟩)
  · intro p
    exact Prod.ext rfl ((F p.1).symm_apply_apply p.2)
  · apply base.continuous.prodMk
    apply Continuous.subtype_mk
    exact (continuous_push_family (I := I) (M := M) (fun z => (s z).symm) hsi hti).comp
      (base.continuous.prodMk
        ((continuous_snd.comp continuous_subtypeVal).comp continuous_subtypeVal))
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtypeVal.comp continuous_fst).prodMk
      ((continuous_push_family s hs ht).comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))

/-- The first tangent prolongation of an ambient map. -/
def ambientTangentLift (f : C^∞⟮J, N; J, N⟯) :
    C^∞⟮J.tangent, TangentBundle J N; J.tangent, TangentBundle J N⟯ :=
  ⟨tangentMap J J f, f.contMDiff.contMDiff_tangentMap (by simp)⟩

/-- F l.391–398. The Serre lifting argument on the geometric exterior. The two
inputs are the interior isotopy section and continuity of tangent prolongation
on ambient diffeomorphisms in the weak Whitney topology. -/
theorem serreFibration_inputs
    (hsec : HasSupportedBallSections n U.chamber disc ambient)
    (hT : Continuous (fun f : Set.range (fun e : N ≃ₘ⟮J, J⟯ N => e.toContMDiffMap) =>
      ambientTangentLift f.val)) :
    TopCat.serreFibrations (_root_.TopCat.ofHom
      (q.inputs (disc := disc) (ambient := ambient) source)) := by
  let projection := q.inputs (disc := disc) (ambient := ambient) source
  have localLift (b : Balls) : ∃ W : TopologicalSpace.Opens Balls, b ∈ W ∧
      IsHurewiczFibration.{0} ((W : Set Balls).restrictPreimage (projection : Ext → Balls)) := by
    obtain ⟨W, hb, L, s, _, hL, hs, hsi, _, _, hf, hc⟩ := hsec b
    let atOne : C(W, W × unitInterval) := ⟨fun z => (z, 1), continuous_id.prodMk continuous_const⟩
    let e := q.sectionProduct source b W (fun z => s z 1) hc
      (fun z x hx => hf z 1 x (fun h => hx (hL h)))
      (hs.comp atOne.continuous)
      (hT.comp ((hs.comp atOne.continuous).subtype_mk fun z => ⟨s z 1, rfl⟩))
      (hsi.comp atOne.continuous)
      (hT.comp ((hsi.comp atOne.continuous).subtype_mk fun z => ⟨(s z 1).symm, rfl⟩))
    exact ⟨W, hb, (isHurewiczFibration_fst _).comp_homeomorph e⟩
  choose W hb hlocal using localLift
  refine TopCat.mem_serreFibrations_iff_cube.mpr fun k f H hH => ?_
  let A := Fin k → unitInterval
  let Cylinder := unitInterval × A
  let Pullback := {q : Cylinder × Ext // H q.1 = projection q.2}
  let p : Pullback → Cylinder := fun z => z.val.1
  let forget : C(Pullback, Ext) := ⟨fun z => z.val.2, continuous_snd.comp continuous_subtypeVal⟩
  let V (b : Balls) : Set Cylinder := H ⁻¹' (W b : Set Balls)
  have hp : IsHurewiczFibration.{0} p := by
    refine isHurewiczFibration_of_isOpenCover (U := V)
      (continuous_fst.comp continuous_subtypeVal) (fun b => (W b).isOpen.preimage H.continuous)
      (fun z => ⟨H z, hb (H z)⟩) ?_
    intro b
    refine isHurewiczFibration_iff.mpr
      ⟨((continuous_fst.comp continuous_subtypeVal).comp continuous_subtypeVal).subtype_mk _,
        fun X _ start h hstart => ?_⟩
    let start' := forget.comp ((ContinuousMap.subtypeVal _).comp start)
    let h' := H.comp ((ContinuousMap.subtypeVal _).comp h)
    obtain ⟨g, hg, hg₀⟩ := ((hlocal b).hasHomotopyLiftingProperty X).exists_lift_of_mem
      start' h' (fun z => (h z).property) (fun x =>
        (congrArg (fun z : V b => H z.val) (hstart x)).trans (start x).val.property)
    exact ⟨⟨fun z => ⟨⟨((h z).val, g z), (congrFun hg z).symm⟩, (h z).property⟩,
        by fun_prop⟩, funext fun _ => rfl, fun x =>
      Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val (hstart x)) (hg₀ x)))⟩
  let start : C(A, Pullback) := ⟨fun x => ⟨((0, x), f x), hH x⟩, by fun_prop⟩
  obtain ⟨g, hg, hg₀⟩ := hp.hasHomotopyLiftingProperty A start
    (ContinuousMap.id Cylinder) (fun _ => rfl)
  exact ⟨forget.comp g, funext fun z => (g z).property.symm.trans (congrArg H (congrFun hg z)),
    fun x => congrArg forget (hg₀ x)⟩

end ExoticS4.Annular.ExteriorProductProfile
