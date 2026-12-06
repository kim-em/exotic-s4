module

public import ExoticS4.Lib.Gluing.ThomWidth
public import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity

/-!
# Framing signs of transverse feet

X l.2228–2237 and F l.2814–2817. The normal collapse is only continuous.
Its value lies on the positive ray of the smooth defining germ in a tube.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepGeometry

open ContinuousMap Filter Set TauCeti Topology
open scoped Topology Manifold ContDiff

private theorem norm_lt_norm_add_of_pos_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v w : V} (hv : v ≠ 0) (hr : ∃ r : ℝ, 0 < r ∧ w = r • v) :
    ‖v‖ < ‖v + w‖ ∧ ‖w‖ < ‖v + w‖ :=
  let ⟨r, hpos, e⟩ := hr
  have eq : v + w = (1 + r) • v := by simp [add_smul, e]
  have hn := norm_pos_iff.mpr hv
  show _ from by
    rw [eq, e, norm_smul, norm_smul, Real.norm_of_nonneg hpos.le,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + r)]
    constructor <;> nlinarith

/-- Positive radial rescaling preserves the local index of an isolated zero
(X l.2233–2235). The radial scale need only exist pointwise, since each
map is strictly closer to their sum than the sum is to zero. -/
private theorem localIndex_of_pos_smul {M E V : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (o : HomologicalOrientation M E 2) (v : HomologicalOrientation V V 2)
    (dim : Module.finrank ℝ V = 2) (f g : C(M, V)) (x : M) (zero : f x = 0)
    (isolated : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0)
    (ray : ∀ᶠ y in 𝓝 x, ∃ r : ℝ, 0 < r ∧ g y = r • f y) :
    o.localIndex v g x = o.localIndex v f x :=
  let ⟨_, _, h⟩ := ray.self_of_nhds
  have zero' : g x = 0 := by simpa [zero] using h
  have norms := isolated.and (eventually_nhdsWithin_of_eventually_nhds ray) |>.mono
    fun y hy => norm_lt_norm_add_of_pos_smul hy.1 hy.2
  have left := o.localIndex_eq_of_norm_sub_lt v dim (f := f + g) (g := g) (x := x)
    (norms.mono fun _ h => by simpa [zero, zero'] using h.1)
  have right := o.localIndex_eq_of_norm_sub_lt v dim (f := f + g) (g := f) (x := x)
    (norms.mono fun _ h => by simpa [zero, zero'] using h.2)
  left.symm.trans right

private theorem continuousRepresentative {M : Type} [TopologicalSpace M] [T4Space M]
    {f : M → SweepNormal} {x : M} {s : Set M} (hs : s ∈ 𝓝 x) (hc : ContinuousOn f s) :
    ∃ g : C(M, SweepNormal), ⇑g =ᶠ[𝓝 x] f :=
  let ⟨K, hK, closed, sub⟩ := exists_mem_nhds_isClosed_subset hs
  let u : C(K, SweepNormal) := ⟨_, (hc.mono sub).domRestrict⟩
  let ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq closed u
  ⟨g, eventually_of_mem hK fun y hy => congrArg (fun q : C(K, SweepNormal) => q ⟨y, hy⟩) hg⟩

variable {W : Type} [TopologicalSpace W] {T : ThomModel} {G : SweepGeometry W T}
    (p : G.LiftedPresentation)

/-- Product charts in the ordered tangent coordinate space of the cut torus (F l.2814–2817). -/
local instance : ChartedSpace SweepNormal (Circle × Circle) :=
  prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (EuclideanSpace ℝ (Fin 1)) Circle

/-- Dimension of the ordered normal coordinates (X l.2228–2235). -/
theorem normalDim : Module.finrank ℝ SweepNormal = 2 := by
  simp [SweepNormal, Module.finrank_prod]

/-- The finite normal chart of the target sphere, oriented in the coordinates
of the original defining germ (X l.2233–2235). -/
def normalChart {N : Type} [TopologicalSpace N] (e : OnePoint E2 ≃ₜ N) :
    C(SweepNormal, N) :=
  e.toContinuousMap.comp ((⟨OnePoint.some, OnePoint.continuous_coe⟩ : C(E2, OnePoint E2)).comp
    G.normalCoordinates.symm.toHomeomorph.toContinuousMap)

private theorem normalChart_open {N : Type} [TopologicalSpace N] (e : OnePoint E2 ≃ₜ N) :
    IsOpenEmbedding (normalChart (G := G) e) :=
  e.isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe.comp
    G.normalCoordinates.symm.toHomeomorph.isOpenEmbedding)

/-- In a neighbourhood of an actual lifted foot the finite normal coordinate
of the collapse has a continuous representative on the torus. Its positive
radial multiplier need not extend continuously to the foot (X l.2229–2235). -/
private theorem normalRead (i : Fin G.numColors) (L : FramedLift T (p.colorSurface i))
    (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (x : p.feet t s i) :
    ∃ g : C(Circle × Circle, SweepNormal),
      (∀ᶠ y in 𝓝 x.val, ((G.normalCoordinates.symm (g y) : E2) : OnePoint E2) =
        L.collapse (G.sliceMap t hs y)) ∧
      ∀ᶠ y in 𝓝 x.val, ∃ r : ℝ, 0 < r ∧ g y = r • p.sliceFrame t s y :=
  let slice := G.sliceMap t hs
  let c := L.collapse.comp slice
  let U := slice ⁻¹' L.tube
  let raw (y : Circle × Circle) := (c y).elim (0 : E2) id
  have hu : U ∈ 𝓝 x.val := (L.isOpen_tube.preimage slice.continuous).mem_nhds
    (L.carrier_subset x.property)
  have eqOn (y) (hy : y ∈ U) : (raw y : OnePoint E2) = c y :=
    let ⟨r, _, h⟩ := L.normal (slice y) hy
    have eq : c y = OnePoint.some (r • p.surface.f (slice y)) := h
    show OnePoint.some ((c y).elim 0 id) = c y from by rw [eq]; rfl
  have hc : ContinuousOn raw U := OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.mpr
    (c.continuous.continuousOn.congr eqOn)
  let ⟨g, hg⟩ := continuousRepresentative hu (G.normalCoordinates.continuous.comp_continuousOn hc)
  ⟨g, (hg.and (eventually_of_mem hu fun _ hy => hy)).mono
    (fun y hy => (congrArg OnePoint.some ((congrArg G.normalCoordinates.symm hy.1).trans
      (G.normalCoordinates.symm_apply_apply _))).trans (eqOn y hy.2)),
    (hg.and (eventually_of_mem hu fun y hy => L.normal (slice y) hy)).mono
      fun y hy =>
        let ⟨r, hr, he⟩ := hy.2
        have eq : c y = OnePoint.some (r • p.surface.f (slice y)) := he
        have rawEq : raw y = r • p.surface.f (slice y) :=
          congrArg (fun z : OnePoint E2 => z.elim 0 id) eq
        ⟨r, hr, hy.1.trans ((congrArg G.normalCoordinates rawEq).trans (map_smul _ _ _))⟩⟩

/-- Choose the orientation of the compact normal sphere so that the finite
normal chart has local degree one at zero (X l.2233–2235). -/
private theorem exists_normal_orientation {N F : Type} [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    (e : OnePoint E2 ≃ₜ N) (v : HomologicalOrientation N F 2) (dim : Module.finrank ℝ F = 2) :
    ∃ v' : HomologicalOrientation N F 2,
      (G.normalOrientation.toHomologicalOrientation normalDim).localIndex
      v' (normalChart (G := G) e) 0 = 1 :=
  let o := G.normalOrientation.toHomologicalOrientation normalDim
  let j := normalChart (G := G) e
  have op := normalChart_open (G := G) e
  let u := o.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn v dim
    op.isLocalHomeomorph.isLocalHomeomorphOn (mem_univ (0 : SweepNormal))
  u.elim (fun h => ⟨v, h⟩) fun h => ⟨-v, (o.localIndex_neg_right v dim j 0).trans (by simp [j, h])⟩

/-- The positive radial normal collapse has local index equal to the signed
framing determinant at every transverse foot. The target chart is normalized
once at zero, independently of the foot and colour (X l.2228–2237). -/
theorem localIndex_footDet {N F : Type} [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    (e : OnePoint E2 ≃ₜ N) (v : HomologicalOrientation N F 2) (dim : Module.finrank ℝ F = 2)
    (norm : (G.normalOrientation.toHomologicalOrientation normalDim).localIndex v
      (normalChart (G := G) e) 0 = 1)
    (i : Fin G.numColors) (L : FramedLift T (p.colorSurface i))
    (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (reg : p.Transverse t s)
    (x : p.feet t s i) :
    (cutTorusOrientation.toHomologicalOrientation normalDim).localIndex v
      (e.toContinuousMap.comp (L.collapse.comp (G.sliceMap t hs))) x.val =
      (SignType.sign (p.footDet t s x.val) : ℤ) :=
  let o := cutTorusOrientation.toHomologicalOrientation normalDim
  let w := G.normalOrientation.toHomologicalOrientation normalDim
  let j := normalChart (G := G) e
  let frame := p.sliceFrame t s
  let ⟨g, hg, hr⟩ := normalRead p i L t hs x
  let ⟨U, hU, hc⟩ := (contMDiffAt_iff_contMDiffOn_nhds (n := 1) (by simp)).mp
    (((reg i).2 x x.property).1.of_le (by simp))
  let ⟨f, hf⟩ := continuousRepresentative hU hc.continuousOn
  have dz : mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, SweepNormal) f x.val =
      mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, SweepNormal) frame x.val := hf.mfderiv_eq
  have inv := (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
    (A := mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, SweepNormal) frame x.val) rfl).2
      ((reg i).2 x x.property).2
  have invf : (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, SweepNormal) f x.val).IsInvertible :=
    dz.symm ▸ inv
  have footZero : L.collapse (G.sliceMap t hs x) = OnePoint.some 0 :=
    (Set.ext_iff.mp L.zero_fiber _).mpr x.property
  have gz : g x = 0 := G.normalCoordinates.symm.injective
    (OnePoint.coe_injective (hg.self_of_nhds.trans footZero) |>.trans (map_zero _).symm)
  have ray := (hr.and hf).mono fun y hy =>
    let ⟨r, pos, eq⟩ := hy.1
    ⟨r, pos, eq.trans (congrArg (r • ·) hy.2.symm)⟩
  have fz : f x = 0 :=
    let ⟨r, pos, eq⟩ := ray.self_of_nhds
    (smul_eq_zero.mp (eq.symm.trans gz)).resolve_left pos.ne'
  have iso := eventually_ne_of_mfderiv_injective invf.injective
  have rindex := localIndex_of_pos_smul o w normalDim f g x fz (by simpa only [fz] using iso) ray
  have slope := Manifold.Orientation.localIndex_toHomologicalOrientation normalDim normalDim
    cutTorusOrientation G.normalOrientation f invf
  have signs : Manifold.Orientation.orientationSign cutTorusOrientation G.normalOrientation f x =
      Manifold.Orientation.orientationSign cutTorusOrientation G.normalOrientation frame x := by
    classical
    simp only [Manifold.Orientation.orientationSign_def,
      Manifold.Orientation.isOrientationPreservingAt_iff,
      Manifold.Orientation.isOrientationReversingAt_iff, dz, normalOrientation,
      Manifold.Orientation.orientationAt_model]
    rfl
  have signDet := (p.transverse_footDet t s reg i x).2
  have chart := o.localIndex_comp w v dim (f := g) (g := j) (x := x.val)
    (eventually_nhdsWithin_of_forall fun z hz => (normalChart_open (G := G) e).injective.ne hz)
  (o.localIndex_congr v dim (hg.mono fun y hy => congrArg e hy.symm)).trans
    (chart.trans (by rw [gz, norm, one_mul, rindex, slope, signs, signDet]))

/-- An integral lift for each colour balances the two *oriented* framing
counts on the actual transverse torus. The sphere chart and its orientation
are chosen once for the whole cut (X l.2229–2235). -/
theorem balanced_of_colorLifts (L : ∀ i, FramedLift T (p.colorSurface i))
    (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (reg : p.Transverse t s) :
    p.Balanced t s :=
  let V := EuclideanSpace ℝ (Fin 3)
  let N := Metric.sphere (0 : V) 1
  letI : Fact (Module.finrank ℝ V = 2 + 1) := ⟨by simp [V]⟩
  let e : OnePoint E2 ≃ₜ N := onePointEquivSphereOfFinrankEq (by simp)
  have dim : Module.finrank ℝ E2 = 2 := by simp [E2]
  let v := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
  let ⟨v', norm⟩ := exists_normal_orientation (G := G) e (v.toHomologicalOrientation dim) dim
  balanced_of_localIndex p (cutTorusOrientation.toHomologicalOrientation normalDim) v' dim e t hs
    reg L fun i x => localIndex_footDet p e v' dim norm i (L i) t hs reg x

/-- The lifts of the marked presentation give balance on every transverse
slice, including slices meeting several colours (X l.2229–2235). -/
theorem LiftedPresentation.balanced (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (reg : p.Transverse t s) : p.Balanced t s :=
  balanced_of_colorLifts p p.colorLift t hs reg

/-- Geometric width at an adapted cut is even for each colour (X l.2229–2235). -/
theorem AdaptedPresentation.two_dvd_width (q : G.AdaptedPresentation)
    (t : Fin G.numCuts) (i : Fin G.numColors) : 2 ∣ q.width t i :=
  ⟨_, (q.width_eq_twice_signedCounts t i
    (q.toLiftedPresentation.balanced t (by norm_num) (q.transverse t))).1⟩

/-- At a positive component on an identity band the actual lift supplies the
balance required by the leading clause of F:4.4 (X l.2233–2237). -/
theorem leading_of_colorLift {k : Type} [Field k] {X : ClosedSmooth4} {orX : X.Orientation}
    {cut : Cut X} {face : FaceTheory k orX cut T} {Y : SweepFaceGeometry face}
    (S : SweepTheory k face Y) (q : Y.geometry.AdaptedPresentation)
    (t : Fin Y.geometry.numCuts) (i : Fin Y.geometry.numColors)
    (band : q.toLiftedPresentation.IdentityBand t) (width : 0 < q.width t i) :
    (Strict.LowerWidth.thick (S.perfectPage.generators Y q t i)).trW
      (S.perfectPage.leadingArrow Y q t i (S.collarReading q t i)) :=
  S.atCuts.leading q t i band
    (q.toLiftedPresentation.balanced t (by norm_num) (q.transverse t)) width

end ExoticS4.SweepGeometry
