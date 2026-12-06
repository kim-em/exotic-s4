/-
Transverse cuts and saturated regular bands of actual fillings (F l.692-713).
-/
module

public import ExoticS4.Lib.Lasagna.Compress
public import ExoticS4.Lib.Movie.CommonSurface
public import ExoticS4.Lib.Movie.CutMorse
public import ExoticS4.Lib.Movie.Geometric
public import ExoticS4.Lib.Movie.RegularSlabs
public import ExoticS4.Lib.Movie.RelativeCutExistence

/-!
# Regular cut bands with all labels clear

The regular continuation lets Sard test the actual framing/height differential.
For a closed ambient four-manifold, the carrier and closed input balls are
compact. Clearing the balls at one ambient regular level and choosing a nearby
regular level on the continued sheet produces a whole regular band. The two
regular-band flows obtained from these hypotheses are intrinsic to their
respective manifolds.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric TauCeti
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
  {S : SurfaceData X} {hole : Set X}
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]

namespace RegularContinuation

variable (C : RegularContinuation S hole)

/-- F l.692-713: the derivative of a normal map on the continued two-manifold
is surjective exactly when it is surjective jointly with the original framing.
The dimension of the target may be one (a cut face) or two (a common surface). -/
theorem isRegularPoint_normal_iff (normal : X → N)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, N) ∞ normal) :
    let := C.chartedSpace
    ∀ x : C.sheet.carrier,
      IsRegularPoint 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, N) (fun y : C.sheet.carrier => normal y) x ↔
      Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : X)).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, N) normal (x : X))) := by
  let := C.chartedSpace
  let := C.isManifold
  intro _ x
  rw [isRegularPoint_iff, show
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, N) (fun y : C.sheet.carrier => normal y) x =
      (mfderiv (𝓡 4) 𝓘(ℝ, N) normal (x : X)).comp
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : C.sheet.carrier → X) x)
    from mfderiv_comp x ((hn x).mdifferentiableAt (by simp))
      (C.isSmoothEmbedding.contMDiff x |>.mdifferentiableAt (by simp))]
  exact
    let A := mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : X)
    let B := mfderiv (𝓡 4) 𝓘(ℝ, N) normal (x : X)
    let L := mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : C.sheet.carrier → X) x
    let hker : L.range = A.ker := C.range_mfderiv x
    let hA : Function.Surjective A := isRegularPoint_iff.mp (C.regular ⟨x, x.property.1⟩)
    ⟨fun h p =>
        let ⟨u, hu⟩ := hA p.1
        let ⟨v, hv⟩ := h (p.2 - B u)
        let hzero : A (L v) = 0 := LinearMap.mem_ker.mp
          (hker ▸ (LinearMap.mem_range.mpr ⟨v, rfl⟩ : L v ∈ L.range))
        ⟨u + L v, Prod.ext
          (by change A (u + L v) = p.1; rw [map_add, hu, hzero, add_zero])
          (by change B (u + L v) = p.2
              rw [map_add, show B (L v) = p.2 - B u from hv, add_comm (B u), sub_add_cancel])⟩,
      fun h b =>
        let ⟨v, hv⟩ := h (0, b)
        let hvker : v ∈ A.ker := LinearMap.mem_ker.mpr (congrArg Prod.fst hv)
        let ⟨w, hw⟩ := LinearMap.mem_range.mp (hker.symm ▸ hvker : v ∈ L.range)
        ⟨w, (congrArg (fun z => B z) hw).trans (congrArg Prod.snd hv)⟩⟩

/-- F l.692-713: generic parallel levels of the normal map to the cap faces
or common surface are transverse to the whole continued filling. -/
theorem dense_regularValues_normal [FiniteDimensional ℝ N] (normal : X → N)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, N) ∞ normal) :
    let := C.chartedSpace
    Dense {a | IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, N)
      (fun x : C.sheet.carrier => normal x) a} := by
  let := C.chartedSpace
  let := C.isManifold
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E4 X
  exact (hn.comp C.isSmoothEmbedding.contMDiff).dense_isRegularValue (by simp)

omit [NormedSpace ℝ N] in
/-- F l.692-713: a saturated band of the continuation is compact when it misses
the holes and the ambient level band is closed. On such a band every point
of the continuation already belongs to the original compact carrier. -/
theorem isCompact_normalBand (normal : X → N) (hn : Continuous normal)
    (hS : IsFramedSurface S hole) {B : Set N} (hB : IsClosed B)
    (hclear : Disjoint (normal ⁻¹' B) hole) :
    IsCompact ((fun x : C.sheet.carrier => normal x) ⁻¹' B) := by
  have heq : (fun x : C.sheet.carrier => normal x) ⁻¹' B =
      Subtype.val ⁻¹' (S.carrier ∩ normal ⁻¹' B) :=
    Set.ext fun x => ⟨fun hx => ⟨(C.carrier_iff x).2
      ⟨x.property.1, x.property.2, Set.disjoint_left.mp hclear hx⟩, hx⟩, And.right⟩
  exact heq.symm ▸ Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    ((hS.isClosed.inter (hB.preimage hn)).isCompact)
    (fun x hx => ⟨⟨x, C.cover hx.1, hS.f_eq_zero x hx.1⟩, rfl⟩)

end RegularContinuation

/-- F l.711-713: in a closed ambient manifold the transverse common-surface
intersection of an actual filling is finite without an extra compactness
hypothesis. -/
theorem finite_filling_commonSurface (F : Filling H X o c) (normal : X → E2)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, E2) ∞ normal)
    (ht : ∀ x ∈ F.surface.carrier, normal x = 0 → TransverseCommonSurface F.surface normal x) :
    {x | x ∈ F.surface.carrier ∧ normal x = 0}.Finite :=
  finite_commonSurface_intersection F.surface F.isFramedSurface normal hn
    (F.isFramedSurface.isClosed.inter (isClosed_singleton.preimage hn.continuous)).isCompact ht

/-- F l.700-701: the compact region formed by the entire closed labeled balls
of an actual filling. -/
def closedInputRegion (F : Filling H X o c) : Set X :=
  ⋃ i, F.chart i '' closedBall (0 : E4) 1

/-- F l.700-701: finite input data supply compactness of the entire protected
region of balls, including their boundary spheres. -/
theorem isCompact_closedInputRegion (F : Filling H X o c) :
    IsCompact (closedInputRegion F) :=
  isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
    (F.isBallChart i).continuousOn

/-- F l.692-713: admissible values are simultaneously regular for the ambient
map and its continued sheet, and miss every input ball. This is open. Only the
part of the continued sheet outside the input balls enters the compactness argument. -/
theorem isOpen_regularValues_off_inputs [FiniteDimensional ℝ N]
    (F : Filling H X o c)
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball 0 1)) (normal : X → N)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, N) ∞ normal) :
    letI := C.chartedSpace
    IsOpen {a | IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal a ∧
      IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, N) (fun x : C.sheet.carrier => normal x) a ∧
      a ∉ normal '' closedInputRegion F} := by
  let := C.chartedSpace
  let := C.isManifold
  let g : C.sheet.carrier → N := fun x => normal x
  have hg : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, N) ∞ g := hn.comp C.isSmoothEmbedding.contMDiff
  let bad : Set C.sheet.carrier := C.portion ∩ {x | ¬ IsRegularPoint 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, N) g x}
  have hbad : IsCompact bad :=
    (C.isCompact_portion F.isFramedSurface.isClosed.isCompact).inter_right
      (isOpen_setOf_isRegularPoint hg (by simp)).isClosed_compl
  have hball : IsCompact (normal '' closedInputRegion F) :=
    (isCompact_closedInputRegion F).image hn.continuous
  have hsubset : (⋃ i, F.chart i '' ball (0 : E4) 1) ⊆ closedInputRegion F :=
    iUnion_mono fun _ => image_mono ball_subset_closedBall
  have hregular (a : N) (ha : a ∉ normal '' closedInputRegion F) :
      IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, N) g a ↔ a ∉ g '' bad :=
    ⟨fun hr ⟨x, ⟨_, hx⟩, hxa⟩ => hx (hr.isRegularPoint hxa),
      fun hb => isRegularValue_iff.mpr fun x hx =>
        not_not.mp fun hxBad =>
          hb ⟨x, ⟨(C.carrier_iff x).2 ⟨x.property.1, x.property.2,
            fun hhole => ha ⟨x, hsubset hhole, hx⟩⟩, hxBad⟩, hx⟩⟩
  have hs : {a | IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal a} ∩
        ((g '' bad)ᶜ ∩ (normal '' closedInputRegion F)ᶜ) =
      {a | IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal a ∧
        IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, N) g a ∧ a ∉ normal '' closedInputRegion F} :=
    Set.ext fun a => ⟨fun ⟨ha, hc, hb⟩ => ⟨ha, (hregular a hb).2 hc, hb⟩,
      fun ⟨ha, hr, hb⟩ => ⟨ha, (hregular a hb).1 hr, hb⟩⟩
  exact hs ▸
    (isOpen_setOf_isRegularValue_of_isClosedMap hn (by simp) hn.continuous.isClosedMap).inter
      ((hbad.image hg.continuous).isClosed.isOpen_compl.inter hball.isClosed.isOpen_compl)

/-- F l.700, 711: a regular ambient face or common surface has dense
complement, so the same ball-clearing motion applies in either codimension. -/
theorem dense_compl_regular_fiber [Nontrivial N] (normal : X → N) (a : N)
    (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal a) :
    Dense (normal ⁻¹' {a})ᶜ := by
  refine dense_iff_inter_open.mpr fun U hU hne => ?_
  by_contra! hzero
  exact let ⟨x, hx⟩ := hne
    let hz : ∀ y ∈ U, normal y = a := fun y hy => not_not.mp fun hya =>
      notMem_empty y (hzero ▸ (show y ∈ U ∩ (normal ⁻¹' {a})ᶜ from ⟨hy, hya⟩))
    let heq : normal =ᶠ[𝓝 x] fun _ => a := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hz
    let hzeroD : mfderiv (𝓡 4) 𝓘(ℝ, N) normal x = 0 :=
      heq.mfderiv_eq.trans (mfderiv_const (I := 𝓡 4) (I' := 𝓘(ℝ, N)) (c := a))
    let ⟨b, hb⟩ := exists_ne (0 : N)
    let ⟨v, hv⟩ := isRegularPoint_iff.mp (ha.isRegularPoint (hz x hx)) b
    hb (hv.symm.trans (congrArg (fun d : E4 →L[ℝ] N => d v) hzeroD))

/-- F l.698-713: from an ambient regular value clear of a filling's balls,
choose an ambient and sheet regular band with center in any prescribed open
neighborhood of that value. The filling and all of its ball charts are fixed. -/
theorem exists_regularCutNeighborhood_of_clear [FiniteDimensional ℝ N]
    (G : Filling H X o c) (normal : X → N) (hn : ContMDiff (𝓡 4) 𝓘(ℝ, N) ∞ normal)
    {a : N} (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal a)
    (hclear : a ∉ normal '' closedInputRegion G) {U : Set N} (hU : IsOpen U) (haU : a ∈ U) :
    ∃ C : RegularContinuation G.surface (⋃ i, G.chart i '' ball 0 1),
      letI := C.chartedSpace
      ∃ b ∈ U, ∃ ε > 0, ∀ t ∈ closedBall b ε,
        IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal t ∧
        IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, N) (fun x : C.sheet.carrier => normal x) t ∧
        t ∉ normal '' closedInputRegion G := by
  obtain ⟨C⟩ := exists_regularContinuation G.isFramedSurface
  let := C.chartedSpace
  let O := {t | IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal t ∧ t ∉ normal '' closedInputRegion G}
  have hO : IsOpen O := (isOpen_setOf_isRegularValue_of_isClosedMap hn (by simp)
    hn.continuous.isClosedMap).inter
      ((isCompact_closedInputRegion G).image hn.continuous).isClosed.isOpen_compl
  have haO : a ∈ O := ⟨ha, hclear⟩
  obtain ⟨b, hb, hbDist, hbAmb, hbBall⟩ :=
    (C.dense_regularValues_normal normal hn).exists_mem_open
      (hU.inter hO) ⟨a, haU, haO⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_regularValues_off_inputs G C normal hn).mem_nhds ⟨hbAmb, hb, hbBall⟩)
  exact ⟨C, b, hbDist, δ / 2, half_pos hδ,
    fun _ ht => hball (closedBall_subset_ball (half_lt_self hδ) ht)⟩

/-- F l.698-713: at every regular ambient reference value an actual filling can
be moved off the fiber, and then one can choose arbitrarily close parallel
levels that are regular on the continued sheet. A positive closed ball of
nearby values has simultaneous ambient regularity, sheet regularity and clearance
of every closed input ball. -/
theorem exists_isotopic_regularCutNeighborhood [FiniteDimensional ℝ N] [Nontrivial N]
    (F : Filling H X o c) (normal : X → N) (hn : ContMDiff (𝓡 4) 𝓘(ℝ, N) ∞ normal)
    (a : N) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal a) {r : ℝ} (hr : 0 < r) :
    ∃ G : Filling H X o c, F.Isotopic G ∧
      ∃ C : RegularContinuation G.surface (⋃ i, G.chart i '' ball 0 1),
        letI := C.chartedSpace
        ∃ b ∈ ball a r, ∃ ε > 0, ∀ t ∈ closedBall b ε,
          IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal t ∧
          IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, N) (fun x : C.sheet.carrier => normal x) t ∧
          t ∉ normal '' closedInputRegion G := by
  obtain ⟨G, hFG, -, hG⟩ := exists_isotopic_locally_generated_balls_avoiding F
    (isClosed_singleton.preimage hn.continuous) (dense_compl_regular_fiber normal a ha)
  have hclear : a ∉ normal '' closedInputRegion G := by
    rintro ⟨x, hx, hxa⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hG i) hi hxa
  obtain ⟨C, hC⟩ := exists_regularCutNeighborhood_of_clear G normal hn ha hclear
    isOpen_ball (mem_ball_self hr)
  exact ⟨G, hFG, C, hC⟩

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- F l.692-713: every point of the continued sheet over a ball-free set of
values is on the original carrier, so this band has no input holes. -/
theorem disjoint_preimage_holes_of_avoids
    (F : Filling H X o c) (normal : X → N) {D : Set N}
    (h : ∀ t ∈ D, t ∉ normal '' closedInputRegion F) :
    Disjoint (normal ⁻¹' D) (⋃ i, F.chart i '' ball (0 : E4) 1) :=
  Set.disjoint_left.mpr fun x hx hy =>
    let ⟨i, hi⟩ := mem_iUnion.mp hy
    h (normal x) hx ⟨x, mem_iUnion.mpr ⟨i, image_mono ball_subset_closedBall hi⟩, rfl⟩

/-- F l.692-709: a regular ambient cut has a nearby closed band with smooth
unit-speed regular flows on the ambient band and on the continued filling.
The band misses every closed input ball. A single germ-preserving ambient
product still requires a comparison between these flows. -/
theorem exists_isotopic_regularSlabFlows
    (F : Filling H X o c) (height : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    {r : ℝ} (hr : 0 < r) :
    ∃ G : Filling H X o c, F.Isotopic G ∧
      ∃ C : RegularContinuation G.surface (⋃ i, G.chart i '' ball 0 1),
        letI := C.chartedSpace
        letI := C.isManifold
        ∃ b ∈ ball a r, ∃ ε > 0,
          (∀ t ∈ Icc (b - ε) (b + ε), t ∉ height '' closedInputRegion G) ∧
          Nonempty (RegularSlabFlow (𝓡 4) height (b - ε) (b + ε)) ∧
          Nonempty (RegularSlabFlow 𝓘(ℝ, Fin 2 → ℝ)
            (fun x : C.sheet.carrier => height x) (b - ε) (b + ε)) := by
  obtain ⟨G, hFG, C, b, hb, ε, hε, hband⟩ :=
    exists_isotopic_regularCutNeighborhood F height hh a ha hr
  exact let := C.chartedSpace
    let := C.isManifold
    let hIcc := fun t (ht : t ∈ Icc (b - ε) (b + ε)) => hband t (Real.closedBall_eq_Icc ▸ ht)
    let hAvoid := fun t ht => (hIcc t ht).2.2
    ⟨G, hFG, C, b, hb, ε, hε, hAvoid,
      nonempty_regularSlabFlow hh (isClosed_Icc.preimage hh.continuous).isCompact
        (fun t ht => (hIcc t ht).1),
      nonempty_regularSlabFlow (hh.comp C.isSmoothEmbedding.contMDiff)
        (C.isCompact_normalBand height hh.continuous G.isFramedSurface isClosed_Icc
          (disjoint_preimage_holes_of_avoids G height hAvoid))
        (fun t ht => (hIcc t ht).2.1)⟩

/-- F l.711-713: move the actual labeled filling and choose a nearby regular
normal fiber. The moved filling meets that common surface transversely, in
finitely many points, and all its input balls are disjoint from the fiber. -/
theorem exists_isotopic_transverseCommonSurface
    (F : Filling H X o c) (normal : X → E2)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, E2) ∞ normal)
    (a : E2) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, E2) normal a)
    {r : ℝ} (hr : 0 < r) :
    ∃ G : Filling H X o c, F.Isotopic G ∧ ∃ b ∈ ball a r,
      IsRegularValue (𝓡 4) 𝓘(ℝ, E2) normal b ∧
      (∀ x ∈ G.surface.carrier, normal x = b →
        TransverseCommonSurface G.surface (fun y => normal y - b) x) ∧
      {x | x ∈ G.surface.carrier ∧ normal x = b}.Finite ∧
      b ∉ normal '' closedInputRegion G := by
  obtain ⟨G, hFG, C, b, hb, ε, hε, hreg⟩ :=
    exists_isotopic_regularCutNeighborhood F normal hn a ha hr
  let := C.chartedSpace
  have htf := hreg b (mem_closedBall_self hε.le)
  have hn' : ContMDiff (𝓡 4) 𝓘(ℝ, E2) ∞ (fun y => normal y - b) := hn.sub contMDiff_const
  have ht x (hx : x ∈ G.surface.carrier) (hxb : normal x = b) :
      TransverseCommonSurface G.surface (fun y => normal y - b) x := by
    let y : C.sheet.carrier := ⟨x, C.cover hx, G.isFramedSurface.f_eq_zero x hx⟩
    have hj := (C.isRegularPoint_normal_iff normal hn y).mp (htf.2.1.isRegularPoint hxb)
    have hd : mfderiv (𝓡 4) 𝓘(ℝ, E2) (fun z => normal z - b) x =
        mfderiv (𝓡 4) 𝓘(ℝ, E2) normal x := by
      change mfderiv (𝓡 4) 𝓘(ℝ, E2) (normal - fun _ => b) x = _
      rw [mfderiv_sub ((hn x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
        mfderiv_const]
      exact sub_zero (mfderiv (𝓡 4) 𝓘(ℝ, E2) normal x : E4 →L[ℝ] E2)
    rw [TransverseCommonSurface, mfderiv_prodMk
      ((G.isFramedSurface.contMDiffAt hx).mdifferentiableAt (by simp))
      ((hn' x).mdifferentiableAt (by simp)), hd]
    exact hj
  exact ⟨G, hFG, b, hb, htf.1, ht,
    by simpa only [sub_eq_zero] using
      finite_filling_commonSurface G (fun y => normal y - b) hn'
        (fun x hx hxb => ht x hx (sub_eq_zero.mp hxb)),
    htf.2.2⟩

/-- F l.698-701: after an arbitrarily small change of reference *level*, the
relative zero-cut selection for the actual filling needs no independent
protected-region regularity or initial ball-avoidance hypotheses. The returned
cut function agrees with the recentered reference height on the cutoff-zero
region. A prescribed reference height whose protected zero level is singular
cannot be repaired by this relative operation. -/
theorem exists_isotopic_relativeCut
    (F : Filling H X o c) (height cutoff : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (hnonneg : ∀ x, 0 ≤ cutoff x)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ G : Filling H X o c, F.Isotopic G ∧
      ∃ C : RegularContinuation G.surface (⋃ i, G.chart i '' ball 0 1),
        letI := C.chartedSpace
        ∃ b ∈ ball a r, ∃ u : ℝ, ‖u‖ < η ∧
          IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
            (fun x : C.sheet.carrier => height x - b + cutoff x * u) 0 ∧
          (∀ x ∈ closedInputRegion G, height x - b + cutoff x * u ≠ 0) ∧
          EqOn (fun x => height x - b + cutoff x * u) (fun x => height x - b)
            {x | cutoff x = 0} := by
  obtain ⟨G, hFG, C, b, hb, ε, hε, hreg⟩ :=
    exists_isotopic_regularCutNeighborhood F height hh a ha hr
  let := C.chartedSpace
  let := C.isManifold
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E4 X
  have htf := hreg b (mem_closedBall_self hε.le)
  exact ⟨G, hFG, C, b, hb, exists_relativeRegularCut_avoiding
    (Subtype.val : C.sheet.carrier → X) (fun x => height x - b) cutoff
    ((hh.sub contMDiff_const).comp C.isSmoothEmbedding.contMDiff)
    (hc.comp C.isSmoothEmbedding.contMDiff)
    (hh.continuous.sub continuous_const) hc.continuous
    (fun x => hnonneg x)
    (fun x _ hx => by
      rw [isRegularPoint_iff_surjective_mvfderiv, Function.comp_def, mvfderiv_sub_const]
      exact isRegularPoint_iff_surjective_mvfderiv.mp (htf.2.1.isRegularPoint (sub_eq_zero.mp hx)))
    (isCompact_closedInputRegion G) (fun x hx h => htf.2.2 ⟨x, hx, sub_eq_zero.mp h⟩) hη⟩

end ExoticS4.Movie
