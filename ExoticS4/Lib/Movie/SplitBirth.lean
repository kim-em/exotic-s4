/- A split birth in the coordinates of a projected spherical link (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.SmoothExteriorRecut
public import ExoticS4.Lib.Movie.SmoothDiagramFraming
public import ExoticS4.Lib.Movie.MorseCriticalValues
public import ExoticS4.Lib.Movie.TraceAssembly
public import ExoticS4.Lib.Gl2.Tangle.Movie.SplitKunnethCoherence
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! # A split birth with stationary framed exterior -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings.SplitBirth

open CategoryTheory Set Gl2.Tangle
open scoped ContDiff Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable (L : FramedLink) (p : LinkPole L)

/-- The spatial link in the pole coordinates of the global diagram, with its original
transported defining equation (F l.1272–1279). -/
def profile : SurfaceData E3 :=
  ⟨range (point L p), normalEquation L p⟩

/-- The projected link and its finite family of actual vertex squares fit in
one planar half-plane, leaving room for the disjoint birth (F l.1272–1275). -/
theorem exists_exterior_bound
    {K : projectionVertices L p → Set (ℝ × ℝ)}
    (hK : ∀ v, IsVertexSquare L p v (K v)) :
    ∃ b : ℝ, (∀ a : Parameter L, point L p a 0 < b) ∧ ∀ v z, z ∈ K v → z.1 < b := by
  have hc : IsCompact (range (projectedPoint L p) ∪ ⋃ v, K v) :=
    (isCompact_range (continuous_projectedPoint L p)).union
      (isCompact_iUnion fun v => (hK v).isCompact)
  obtain ⟨b, hb⟩ := (hc.image continuous_fst).bddAbove
  exact ⟨b + 1,
    fun a => (hb ⟨projectedPoint L p a, Or.inl (mem_range_self a), rfl⟩).trans_lt (lt_add_one b),
    fun v z hz => (hb ⟨z, Or.inr (mem_iUnion.mpr ⟨v, hz⟩), rfl⟩).trans_lt (lt_add_one b)⟩

/-- In the same plane and at depth zero, use the standard local Morse graph with
centre at first coordinate (b+3) (F l.1274–1279). -/
def coordinates (b : ℝ) (z : SlabSpace E3) : MorseModel.Ambient :=
  (z.1, (z.2 0 - (b + 3), z.2 1), z.2 2)

/-- The standard cup continued past both cuts, in the coordinates of the exterior
(F l.1274–1279). -/
def core (b : ℝ) : SurfaceData (SlabSpace E3) :=
  ⟨{z | z.1 < 2 ∧ MorseModel.normal .birth (coordinates b z) = 0},
    MorseModel.normal .birth ∘ coordinates b⟩

/-- The entire continued cup lies in a planar half-plane disjoint from the exterior
(F l.1274–1275). -/
theorem core_separated (b : ℝ) {z : SlabSpace E3} (hz : z ∈ (core b).carrier) :
    b + 1 < z.2 0 := by
  change z.1 < 2 ∧ MorseModel.normal .birth (coordinates b z) = 0 at hz
  have he := (MorseModel.normal_eq_zero_iff .birth _).mp hz.2
  change z.1 = (z.2 0 - (b + 3)) ^ 2 + (z.2 1) ^ 2 ∧ z.2 2 = 0 at he
  by_contra! h
  have hsq : (2 : ℝ) ^ 2 ≤ (b + 3 - z.2 0) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith [sq_nonneg (z.2 1)]

/-- Parametrize the translated Morse graph by its two planar coordinates
(F l.1274–1279). -/
def diskGraph (b : ℝ) (u : MorseModel.Domain) : SlabSpace E3 :=
  (MorseModel.height .birth u, WithLp.toLp 2 ![b + 3 + u.1, u.2, 0])

/-- The planar coordinates give a smooth left inverse to the continued cup
disk, including at its minimum (F l.1274–1279). -/
theorem diskGraph_isSmoothEmbedding (b : ℝ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, MorseModel.Domain) 𝓘(ℝ, SlabSpace E3) ∞ (diskGraph b) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have h₁ : ContDiff ℝ ∞ (fun u : MorseModel.Domain => ![b + 3 + u.1, u.2, 0]) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_const.add contDiff_fst
    · exact contDiff_snd
    · exact contDiff_const
  have h₂ : ContDiff ℝ ∞ (diskGraph b) :=
    (MorseModel.smooth_height .birth).prodMk (e.symm.contDiff.comp h₁)
  have h₃ : ContDiff ℝ ∞ (fun z : SlabSpace E3 => (coordinates b z).2.1) := by
    change ContDiff ℝ ∞ (fun z : SlabSpace E3 =>
      (EuclideanSpace.proj 0 z.2 - (b + 3), EuclideanSpace.proj 1 z.2))
    exact ((((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).sub
      contDiff_const).prodMk ((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd))
  exact h₂.contMDiff.isSmoothEmbedding_of_leftInverse (by simp) (h₃.of_le (by simp)).contMDiff
    (fun u => by simp [diskGraph, coordinates])

/-- The core of the height band is exactly the graph over a closed unit disk
(F l.1274–1279). -/
theorem core_disk (b : ℝ) :
    (traceOn (core b) (Icc (-1) 1)).carrier =
      diskGraph b '' {u : MorseModel.Domain | MorseModel.height .birth u ≤ 1} := by
  ext z
  constructor
  · rintro ⟨hz, ht⟩
    obtain ⟨hh, hd⟩ := (MorseModel.normal_eq_zero_iff .birth _).mp hz.2
    let u := (coordinates b z).2.1
    change z.1 = MorseModel.height .birth u at hh
    change z.2 2 = 0 at hd
    have hu : MorseModel.height .birth u ≤ 1 := hh ▸ ht.2
    refine ⟨u, hu, Prod.ext hh.symm ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [diskGraph, u, coordinates, hd]
  · rintro ⟨u, hu, rfl⟩
    change MorseModel.height .birth u ≤ 1 at hu
    have hc : coordinates b (diskGraph b u) = MorseModel.graph .birth u := by
      simp [coordinates, diskGraph, MorseModel.graph]
    have hn : 0 ≤ MorseModel.height .birth u := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hlower : (-1 : ℝ) ≤ (diskGraph b u).1 := (by norm_num : (-1 : ℝ) ≤ 0).trans hn
    exact ⟨⟨hu.trans_lt (by norm_num), by rw [hc, MorseModel.normal_graph]⟩, hlower, hu⟩

/-- Put the cup and the unchanged exterior in the same projection. The two open
half-planes are disjoint and cover their respective sheets throughout the band
(F l.1272–1279). -/
def exterior (b : ℝ) : TraceExterior E3 where
  placement := Diffeomorph.refl _ _ _
  height_eq := fun _ => rfl
  innerDomain := ⟨{z | b + 1 < z.2 0},
    isOpen_lt continuous_const ((EuclideanSpace.proj 0).continuous.comp continuous_snd)⟩
  outerDomain := ⟨{z | z.2 0 < b + 1},
    isOpen_lt ((EuclideanSpace.proj 0).continuous.comp continuous_snd) continuous_const⟩
  exterior := productTrace (profile L p) univ

/-- Attach the actual stationary projected link to the translated cup
(F l.1272–1279). -/
def continuation (b : ℝ) : SurfaceData (SlabSpace E3) :=
  (exterior L p b).attach (core b)

/-- Alongside the cup the original exterior is stationary with its full
ordered normal germ, also at off-sheet points (F l.1272–1279). -/
theorem continuation_exterior (b : ℝ) :
    AgreeOn (continuation L p b) (productTrace (profile L p) univ)
      (exterior L p b).outerDomain :=
  TraceExterior.attach_agrees_exterior _ _ (fun z hz =>
    (lt_asymm (show b + 1 < z.2 0 from hz.1) (show z.2 0 < b + 1 from hz.2)).elim)

/-- In the cup half-plane the full ordered normal equation is that of the
same elementary graph (F l.1272–1279). -/
theorem continuation_core (b : ℝ) :
    AgreeOn (continuation L p b) (core b) (exterior L p b).innerDomain := by
  have h : AgreeOn (core b) (exterior L p b).exterior
      ((exterior L p b).innerDomain ∩ (exterior L p b).outerDomain : Set (SlabSpace E3)) :=
    fun z hz => (lt_asymm (show b + 1 < z.2 0 from hz.1)
      (show z.2 0 < b + 1 from hz.2)).elim
  have hmap : (core b).map (exterior L p b).placement.toHomeomorph.toEquiv = core b :=
    congrArg₂ SurfaceData.mk (show id '' (core b).carrier = (core b).carrier from image_id _) rfl
  rw [continuation, TraceExterior.attach, hmap]
  exact pasteSurface_agree_left h

/-- The standard cup has no incoming circle below the critical height
(F l.1274–1279). -/
theorem core_lower (b : ℝ) (z : E3) :
    (-1, z) ∉ (core b).carrier := by
  intro h
  have hheight := ((MorseModel.normal_eq_zero_iff .birth _).mp h.2).1
  change (-1 : ℝ) = (z 0 - (b + 3)) ^ 2 + (z 1) ^ 2 at hheight
  nlinarith [sq_nonneg (z 0 - (b + 3)), sq_nonneg (z 1)]

/-- The upper slice of the physical cup is the unit circle in the projection
plane, at depth zero (F l.1274–1279). -/
theorem core_upper (b : ℝ) (z : E3) :
    (1, z) ∈ (core b).carrier ↔ (z 0 - (b + 3)) ^ 2 + (z 1) ^ 2 = 1 ∧ z 2 = 0 := by
  change ((1 : ℝ) < 2 ∧ MorseModel.normal .birth (coordinates b (1, z)) = 0) ↔ _
  rw [MorseModel.normal_eq_zero_iff]
  change ((1 : ℝ) < 2 ∧ (1 = (z 0 - (b + 3)) ^ 2 + (z 1) ^ 2 ∧ z 2 = 0)) ↔ _
  simp [eq_comm]

/-- Along a vertical normal offset to the newborn circle the full ordered defining
coordinates are `(0, t)`. The vertical reference vector therefore has constant
nonzero phase on the entire circle, giving framing correction zero (F l.1276–1279). -/
theorem core_upper_vertical (b : ℝ) (z : E3) (hz : (1, z) ∈ (core b).carrier) (t : ℝ) :
    (core b).f (1, z + EuclideanSpace.single 2 t) = WithLp.toLp 2 ![0, t] := by
  obtain ⟨hr, hd⟩ := (core_upper b z).mp hz
  simp [core, coordinates, MorseModel.normal, MorseModel.height, EuclideanSpace.single, hr, hd]


/-- At each height the placed carrier is exactly the union of the stationary
spatial link and the corresponding cup slice (F l.1272–1279). -/
theorem continuation_mem_iff (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b)
    (t : ℝ) (z : E3) :
    (t, z) ∈ (continuation L p b).carrier ↔
      z ∈ (profile L p).carrier ∨ (t, z) ∈ (core b).carrier := by
  have hmap : (core b).map (exterior L p b).placement.toHomeomorph.toEquiv = core b :=
    congrArg₂ SurfaceData.mk (show id '' (core b).carrier = (core b).carrier from image_id _) rfl
  rw [continuation, TraceExterior.attach, hmap]
  change (((t, z) ∈ (core b).carrier ∧ b + 1 < z 0) ∨
    (t ∈ (univ : Set ℝ) ∧ z ∈ (profile L p).carrier) ∧ z 0 < b + 1) ↔ _
  exact ⟨fun h => h.elim (fun h' => Or.inr h'.1) (fun h' => Or.inl h'.1.2),
    fun h => h.elim
      (fun he => Or.inr ⟨⟨mem_univ _, he⟩, by
        obtain ⟨a, rfl⟩ := he
        exact (hb a).trans (lt_add_one b)⟩)
      (fun hc => Or.inl ⟨hc, core_separated b hc⟩)⟩

/-- The first and last slices used by the empty and round endpoints of the
framed Morse word (F l.1272–1279). -/
theorem continuation_endpoints (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b) (z : E3) :
    ((-1, z) ∈ (continuation L p b).carrier ↔ z ∈ (profile L p).carrier) ∧
      ((1, z) ∈ (continuation L p b).carrier ↔
        z ∈ (profile L p).carrier ∨
          (z 0 - (b + 3)) ^ 2 + (z 1) ^ 2 = 1 ∧ z 2 = 0) := by
  simp only [continuation_mem_iff L p b hb, core_lower, or_false, core_upper, and_self]

section CriticalValues

open Filter Metric
open scoped Topology

local notation "Ambient" => SlabSpace E3

private def heightBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def spatialBump (b : ℝ) : ContDiffBump (b + 3) where
  rIn := 1
  rOut := 3 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The critical-value contribution is retained near the minimum and
vanishes near both regular cuts and the stationary exterior (F l.583–598). -/
@[no_expose] def criticalValueCutoff (b : ℝ) (x : Ambient) : ℝ :=
  heightBump x.1 * spatialBump b (x.2 0)

/-- The normal equation interpolates smoothly across the cutoff
(F l.583–598). -/
theorem criticalValueCutoff_contDiff (b : ℝ) : ContDiff ℝ ∞ (criticalValueCutoff b) :=
  (heightBump.contDiff.comp contDiff_fst).mul
    ((spatialBump b).contDiff.comp
      ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd))

/-- In the core neighbourhood the normal chart retains the full
critical-value function (F l.583–598). -/
theorem criticalValueCutoff_eq_one {b : ℝ} {x : Ambient}
    (ht : |x.1| ≤ 1 / 4) (hx : dist (x.2 0) (b + 3) ≤ 1) :
    criticalValueCutoff b x = 1 := by
  rw [criticalValueCutoff, heightBump.one_of_mem_closedBall (by
    simpa [heightBump, Real.dist_eq] using ht),
    (spatialBump b).one_of_mem_closedBall hx, one_mul]

/-- Both regular height collars and the stationary side lie outside the
support of the critical-value contribution (F l.583–598). -/
theorem criticalValueCutoff_eq_zero {b : ℝ} {x : Ambient}
    (hx : (1 / 2 : ℝ) ≤ |x.1| ∨ x.2 0 ≤ b + 1) :
    criticalValueCutoff b x = 0 := by
  rcases hx with ht | hs
  · simp [criticalValueCutoff, heightBump.zero_of_le_dist (by
        simpa [heightBump, Real.dist_eq] using ht)]
  · have hd : (3 / 2 : ℝ) ≤ dist (x.2 0) (b + 3) := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    simp [criticalValueCutoff, (spatialBump b).zero_of_le_dist hd]

/-- The split quadratic core carries the graph equation with the
specified critical heights, padded out to the old equations on its end
collars (F l.583–598). -/
def coreWithCriticalValues (b : ℝ) (δ : ℝ → ℝ) : SurfaceData Ambient :=
  ⟨(core b).carrier, fun x =>
    MorseModel.normalWithCriticalValues .birth (criticalValueCutoff b x) δ (coordinates b x)⟩

/-- The padded equation cuts out exactly the continued cup in its height
range (F l.583–598). -/
theorem coreWithCriticalValues_mem_iff (b : ℝ) (δ : ℝ → ℝ) (hδ : δ 0 = 0)
    {x : Ambient} :
    x ∈ (coreWithCriticalValues b δ).carrier ↔
      x.1 < 2 ∧ (coreWithCriticalValues b δ).f x = 0 :=
  and_congr_right fun _ =>
    (MorseModel.normalWithCriticalValues_eq_zero_iff .birth _ δ hδ (coordinates b x)).symm

/-- Near the minimum, fixed ordered normal values cut out a translate of
the quadratic height graph by their actual critical value (F l.583–598). -/
theorem coreWithCriticalValues_fibre {b : ℝ} (δ : ℝ → ℝ) (hδ : Continuous δ)
    {x : Ambient} (ht : |x.1| ≤ 1 / 4) (hx : dist (x.2 0) (b + 3) ≤ 1) (n : E2) :
    (coreWithCriticalValues b δ).f x = n ↔
      x.1 = (n 0 + δ (n 1)) + MorseModel.height .birth (coordinates b x).2.1 ∧
      x.2 2 = n 1 := by
  change MorseModel.normalWithCriticalValues .birth (criticalValueCutoff b x) δ
    (coordinates b x) = n ↔ _
  rw [criticalValueCutoff_eq_one ht hx, ←
    MorseModel.graphDefiningMap_criticalValueCoordinates .birth δ hδ (coordinates b x)]
  exact MorseModel.graphDefiningMap_criticalValue_eq_iff .birth δ hδ (coordinates b x) n

/-- On each nearby ordered normal fibre the minimum is attained over the
centre of the projected cup and equals the prescribed critical value
(F l.583–598). -/
theorem coreWithCriticalValues_isLeast (b : ℝ) (δ : ℝ → ℝ) (hδ : Continuous δ)
    (n : E2) (hn : |n 0 + δ (n 1)| ≤ 1 / 4) :
    IsLeast (Prod.fst '' {x : Ambient | |x.1| ≤ 1 / 4 ∧
      dist (x.2 0) (b + 3) ≤ 1 ∧ (coreWithCriticalValues b δ).f x = n})
      (n 0 + δ (n 1)) := by
  constructor
  · let x : Ambient :=
      (n 0 + δ (n 1), EuclideanSpace.single 0 (b + 3) + EuclideanSpace.single 2 (n 1))
    have hx₀ : x.2 0 = b + 3 := by simp [x, EuclideanSpace.single]
    have hx : dist (x.2 0) (b + 3) ≤ 1 := by simp [hx₀]
    refine ⟨x, ⟨hn, hx, (coreWithCriticalValues_fibre δ hδ hn hx n).mpr ?_⟩, rfl⟩
    simp [coordinates, MorseModel.height, x, EuclideanSpace.single]
  · rintro _ ⟨x, ⟨ht, hx, hnx⟩, rfl⟩
    rw [((coreWithCriticalValues_fibre δ hδ ht hx n).mp hnx).1]
    exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The original stationary exterior is attached to the new core in its
original spatial coordinates and at the original height (F l.583–598). -/
def continuationWithCriticalValues (b : ℝ) (δ : ℝ → ℝ) : SurfaceData Ambient :=
  (exterior L p b).attach (coreWithCriticalValues b δ)

@[simp] theorem continuationWithCriticalValues_carrier (b : ℝ) (δ : ℝ → ℝ) :
    (continuationWithCriticalValues L p b δ).carrier = (continuation L p b).carrier := rfl

/-- The full ordered equation of the inserted core is available on the
original cup half-plane (F l.583–598). -/
theorem continuationWithCriticalValues_core (b : ℝ) (δ : ℝ → ℝ) :
    AgreeOn (continuationWithCriticalValues L p b δ) (coreWithCriticalValues b δ)
      (exterior L p b).innerDomain := by
  have hmap : (coreWithCriticalValues b δ).map (exterior L p b).placement.toHomeomorph.toEquiv =
      coreWithCriticalValues b δ :=
    congrArg₂ SurfaceData.mk (show id '' (core b).carrier = (core b).carrier from image_id _) rfl
  rw [continuationWithCriticalValues, TraceExterior.attach, hmap]
  exact pasteSurface_agree_left fun x hx =>
    (lt_asymm (show b + 1 < x.2 0 from hx.1) (show x.2 0 < b + 1 from hx.2)).elim

/-- Relative comparison of the attached template with the corresponding
change of defining function on the entire continued band (F l.583–598). -/
theorem continuationWithCriticalValues_f (b : ℝ) (δ : ℝ → ℝ) (x : Ambient) :
    (continuationWithCriticalValues L p b δ).f x =
      (continuation L p b).f x - (criticalValueCutoff b x * δ ((continuation L p b).f x 1)) •
        EuclideanSpace.single 0 1 := by
  classical
  by_cases hx : b + 1 < x.2 0
  · rw [(continuationWithCriticalValues_core L p b δ x hx).2, (continuation_core L p b x hx).2]
    simp [coreWithCriticalValues, core, MorseModel.normalWithCriticalValues,
      MorseModel.normal, coordinates]
  · rw [criticalValueCutoff_eq_zero (Or.inr (le_of_not_gt hx)), zero_mul, zero_smul, sub_zero]
    change ((exterior L p b).attach (coreWithCriticalValues b δ)).f x =
      ((exterior L p b).attach (core b)).f x
    simp only [TraceExterior.attach, pasteSurface,
      Set.piecewise_eq_of_notMem _ _ _ (show x ∉ (exterior L p b).innerDomain from hx)]

/-- The attached template recovers both original extended regular bands,
including their off-sheet normal offsets and the stationary exterior
(F l.583–598, 698–713). -/
theorem continuationWithCriticalValues_agrees (b : ℝ) (δ : ℝ → ℝ) :
    AgreeOn (continuationWithCriticalValues L p b δ) (continuation L p b)
      {x | (1 / 2 : ℝ) < |x.1| ∨ x.2 0 < b + 1} := by
  intro x hx
  have hw := criticalValueCutoff_eq_zero (hx.imp le_of_lt le_of_lt)
  exact ⟨Iff.rfl, by rw [continuationWithCriticalValues_f, hw, zero_mul, zero_smul, sub_zero]⟩

/-- The round collar in the original split projection, parametrized by
a unit planar direction and its two ordered normal offsets (F l.583–598). -/
def roundCollarPoint (b s n z : ℝ) (u : MorseModel.Domain) : Ambient :=
  let x := MorseModel.roundFrom true s n z u
  (x.1, WithLp.toLp 2 ![b + 3 + x.2.1.1, x.2.1.2, x.2.2])

/-- The outgoing regular band is the radial transport of the round
circle. On its normal offsets the full defining equation is the
unchanged pair `(n,z)` (F l.583–598, 1276–1279). -/
theorem continuationWithCriticalValues_roundCollar (b : ℝ) (δ : ℝ → ℝ)
    {s n : ℝ} (z : ℝ) (u : MorseModel.Domain) (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hs : (1 / 2 : ℝ) < s) (hr : 0 ≤ s - n) (hr' : s - n < 4) :
    (continuationWithCriticalValues L p b δ).f (roundCollarPoint b s n z u) =
      WithLp.toLp 2 ![n, z] := by
  let x := roundCollarPoint b s n z u
  have ht : (1 / 2 : ℝ) < |x.1| := hs.trans_le (le_abs_self s)
  have hu₁ : -1 ≤ u.1 := by nlinarith [sq_nonneg u.2]
  have hsqrt : Real.sqrt (s - n) < 2 := by
    nlinarith [Real.sq_sqrt hr, Real.sqrt_nonneg (s - n)]
  have hx : b + 1 < x.2 0 := by
    change b + 1 < b + 3 + u.1 * Real.sqrt (s - n)
    linarith [mul_le_mul_of_nonneg_right hu₁ (Real.sqrt_nonneg (s - n))]
  have hc : coordinates b x = MorseModel.roundFrom true s n z u := by
    simp [coordinates, x, roundCollarPoint, MorseModel.roundFrom]
  change (continuationWithCriticalValues L p b δ).f x = _
  rw [(continuationWithCriticalValues_agrees L p b δ x (Or.inl ht)).2,
    (continuation_core L p b x hx).2]
  change MorseModel.normal .birth (coordinates b x) = _
  rw [hc]
  exact MorseModel.normal_roundFrom true s n z u hu hr

/-- Any cut in either adjoining regular band has an open padding with the
original continuation, so the two defining germs can be pasted there
(F l.596–598, 698–713). -/
def criticalValueSeam (b : ℝ) (δ : ℝ → ℝ) (m : ℝ) (hm : (1 / 2 : ℝ) < |m|) :
    PaddedMovieSeam (continuationWithCriticalValues L p b δ) (continuation L p b) m where
  padding := ⟨{x : Ambient | (1 / 2 : ℝ) < |x.1|},
    isOpen_lt continuous_const continuous_fst.abs⟩
  covers := fun x hx => show (1 / 2 : ℝ) < |x.1| from
    (mem_singleton_iff.mp hx.2).symm ▸ hm
  agrees := fun x hx => continuationWithCriticalValues_agrees L p b δ x (Or.inl hx)

private theorem joinTrace_eq {S A B : SurfaceData Ambient} {m : ℝ}
    (hA : A.carrier = S.carrier) (hB : B.carrier = S.carrier)
    (hleft : EqOn A.f S.f (Prod.fst ⁻¹' Iic m))
    (hright : EqOn B.f S.f (Prod.fst ⁻¹' Ioi m)) :
    joinTrace A B m = S := by
  refine congrArg₂ SurfaceData.mk ?_ (funext fun x => ?_)
  · rw [hA, hB, ← inter_union_distrib_left, ← preimage_union, Iic_union_Ici, preimage_univ,
      inter_univ]
  · exact (le_or_gt x.1 m).elim
      (fun h => (joinTrace_f_left A B h).trans (hleft h))
      (fun h => (joinTrace_f_right A B h).trans (hright h))

/-- Glue the two original regular continuations to the modified cup.
All three pieces use the same physical height. The two open collars
identify their complete ordered defining maps (F l.582–598, 698–713). -/
theorem criticalValue_join_regular (b : ℝ) (δ : ℝ → ℝ) {lo hi : ℝ}
    (hlo : lo < -(1 / 2 : ℝ)) (hhi : (1 / 2 : ℝ) < hi) :
    joinTrace
        (joinTrace (continuation L p b) (continuationWithCriticalValues L p b δ) lo)
        (continuation L p b) hi =
      continuationWithCriticalValues L p b δ := by
  have hcarrier := continuationWithCriticalValues_carrier L p b δ
  have hlo' : (1 / 2 : ℝ) < |lo| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hhi' : (1 / 2 : ℝ) < |hi| := hhi.trans_le (le_abs_self hi)
  have hleft : joinTrace (continuation L p b) (continuationWithCriticalValues L p b δ) lo =
      continuationWithCriticalValues L p b δ :=
    joinTrace_eq hcarrier.symm rfl
      (fun x hx => by
        have ht : x.1 ≤ lo := hx
        have habs : (1 / 2 : ℝ) < |x.1| := by
          rw [abs_of_neg (by linarith)]
          linarith
        exact ((criticalValueSeam L p b δ lo hlo').agrees x habs).2.symm)
      (fun _ _ => rfl)
  rw [hleft]
  refine joinTrace_eq rfl hcarrier.symm (fun _ _ => rfl) fun x hx => ?_
  exact ((criticalValueSeam L p b δ hi hhi').agrees x
    (hhi.trans ((show hi < x.1 from hx).trans_le (le_abs_self x.1)))).2.symm

end CriticalValues

section Film

variable {R k : Type} [CommRing R] {P : Gl2.Pigments R}

local notation "B₀" => MorseModel.closedBoundary

/-- The closed exterior lies in the other factor from the cup, with no
attaching ports (F l.1272–1279). -/
def context (D : Diagram P k Empty) : DiagramContext P k Empty Empty :=
  .close emptyEmbed (.reglue (Equiv.refl _) (.right D .hole))

/-- There are no ports between the two factors of the split birth. Crossings
and components keep their original factor labels (F l.1272–1279). -/
def framedContext (D : FramedDiagram P k B₀) : FramedContext P k B₀ B₀ where
  algebra := context D.diagram
  decorate E :=
    { components := D.decoration.components + E.decoration.components
      boundaryComponent := Sum.elim Empty.elim Empty.elim
      boundary_shape := fun _ => Or.inl (fun x => nomatch x)
      overComponent := Fin.addCases
        (fun j => Fin.castAdd E.decoration.components (D.decoration.overComponent j))
        (fun j => Fin.natAdd D.decoration.components (E.decoration.overComponent j))
      underComponent := Fin.addCases
        (fun j => Fin.castAdd E.decoration.components (D.decoration.underComponent j))
        (fun j => Fin.natAdd D.decoration.components (E.decoration.underComponent j))
      correction := Fin.addCases D.decoration.correction E.decoration.correction }

/-- A split exterior is the actual stationary spatial projection with its
transported framing and a planar half-plane available for the cup
(F l.1272–1279). -/
inductive BirthExterior : {C C' : Type} → {B : DiagramBoundary C} →
    {B' : DiagramBoundary C'} → FramedContext P k B B' → Type
  | split {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
      (hK : ∀ v, IsVertexSquare L p v (K v))
      (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
      (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b) :
      BirthExterior (framedContext (globalFramedDiagram hK hdisj P k))
  | splitWithQuadraticCriticalValues
      {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
      (hK : ∀ v, IsVertexSquare L p v (K v))
      (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
      (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b) (coefficient : ℝ) :
      BirthExterior (framedContext (globalFramedDiagram hK hdisj P k))

/-- Local templates for Morse cores with a split exterior (F l.1272–1279). -/
def templates (P : Gl2.Pigments R) (k : Type) : LocalTemplates P k Empty where
  additional _ _ _ _ := Empty
  morse _ _ _ := MorseModel.Core
  exterior := BirthExterior

/-- The continued surface of the cup inserted in the certified split exterior
(F l.1272–1279). -/
def BirthExterior.continuedCup {C C' : Type} {B : DiagramBoundary C}
    {B' : DiagramBoundary C'} {H : FramedContext P k B B'} :
    BirthExterior H → SurfaceData (SlabSpace E3)
  | .split (L := L) (p := p) _ _ b _ => continuation L p b
  | .splitWithQuadraticCriticalValues (L := L) (p := p) _ _ b _ a =>
      continuationWithCriticalValues L p b (fun z => a * z ^ 2)

/-- In this vocabulary the Morse matrices give every nonidentity local map
(F l.1272–1279). -/
def evaluator (P : Gl2.Pigments R) (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    (templates P k).SignedEvaluator :=
  fun model => model.model.elim

/-- The exact decorated word of the cup, with the stationary exterior inserted
by the ordinary planar context constructor (F l.1272–1279). -/
def film (D : FramedDiagram P k B₀) (ext : BirthExterior (framedContext D)) :
    FramedMovie (templates P k) ((framedContext D).plug (MorseModel.emptyDiagram 0))
      ((framedContext D).plug (MorseModel.roundDiagram 0 (-1))) :=
  .inContext (framedContext D) ext (.morse (MorseModel.birth 0) (MorseModel.Core.cup 0))

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The frozen cup selects the undotted birth label with positive phase. In the
pigment basis its coefficient on each of the two labels is the inverse pigment
weight of that label (F l.1272–1279). -/
theorem birth_coefficient (s : Bool) :
    ((MorseModel.birth (P := P) (k := k) 0).map.f () ()).val
      (fun e => nomatch e) (fun _ => s) = (↑((P.r s)⁻¹) : R) := by
  simp only [MorseModel.birth, Morse.map, FoamCat.birthMap, Cx.singleMap, FoamCat.birth,
    FoamCat.homMk, Web.birthMat, Web.chi]
  split
  · exact one_mul _
  · rename_i h
    exact (h ⟨(fun e => nomatch e), funext fun e => nomatch e⟩).elim

/-- The raw movie map is insertion of the specified signed cup, independently
of how other types of clips are evaluated (F l.1272–1279). -/
theorem film_rawMap (D : FramedDiagram P k B₀) (ext : BirthExterior (framedContext D))
    (evaluate : (templates P k).SignedEvaluator) :
    (film D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluate) =
      (framedContext D).algebra.map (MorseModel.birth 0).map := rfl

/-- The stored outgoing shift of the placed cup is a shift of the entire
closed complex, after adjoining the circle with blackboard correction zero
(F l.1276–1280). -/
def targetNormalization (D : Diagram P k Empty) :
    ((context D).plug (MorseModel.roundDiagram 0 (-1)).diagram).complex ≅
      (FoamCat.shiftCx (-1)).obj ((context D).plug (MorseModel.roundDiagram 0 0).diagram).complex :=
  Diagram.composeFlatOffsetIso (Equiv.refl _) emptyEmbed D
    (MovieTool.BentMorse.bareCircle 0) (-1)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem reglue_empty_web (X : FoamCat P k (Empty ⊕ Empty)) :
    X.web.reglue (Equiv.refl _) = X.web :=
  Web.ext (Equiv.ext fun a => X.web.reglue_next_of_notMem _ (p := a)
    (by rintro ⟨i, _⟩; exact i.elim Empty.elim Empty.elim)) rfl

private theorem reglue_empty (X : FoamCat P k (Empty ⊕ Empty)) :
    (FoamCat.reglue (Equiv.refl _)).obj X = X :=
  congrArg (fun W => (⟨X.E, W, X.shift⟩ : FoamCat P k (Empty ⊕ Empty))) (reglue_empty_web X)

/-- The split context computes the closed tensor product in the specified order
(F l.1272–1283). -/
theorem placed_complex (D E : FramedDiagram P k B₀) :
    ((framedContext D).plug E).diagram.complex =
      closedTensor.tensor D.diagram.complex E.diagram.complex := by
  let F := FoamCat.reindex (P := P) (k := k) emptyEmbed
  let G := FoamCat.reglue (P := P) (k := k) (Equiv.refl (Empty ⊕ Empty))
  let K := FoamCat.tensor.tensor D.diagram.complex E.diagram.complex
  have hG : (Cx.map G).obj K = K := by
    have h : G = 𝟭 _ := Functor.hext reglue_empty fun X Y _ =>
      (Subtype.heq_iff_coe_eq (fun M => show
        Gl2.Tangle.IsFoam P k (X.web.reglue (Equiv.refl _)) (Y.web.reglue (Equiv.refl _))
          (Y.shift - X.shift) M ↔
          Gl2.Tangle.IsFoam P k X.web Y.web (Y.shift - X.shift) M from by
        rw [reglue_empty_web X, reglue_empty_web Y])).2 rfl
    let mapComplex (J : {J : FoamCat P k (Empty ⊕ Empty) ⥤ FoamCat P k (Empty ⊕ Empty) //
        J.Additive}) :=
      letI := J.property
      (Cx.map J.val).obj K
    let J₁ : {J : FoamCat P k (Empty ⊕ Empty) ⥤ FoamCat P k (Empty ⊕ Empty) // J.Additive} :=
      ⟨G, inferInstance⟩
    let J₂ : {J : FoamCat P k (Empty ⊕ Empty) ⥤ FoamCat P k (Empty ⊕ Empty) // J.Additive} :=
      ⟨𝟭 _, inferInstance⟩
    have hJ : J₁ = J₂ := Subtype.ext h
    exact congrArg mapComplex hJ
  change (Cx.map F).obj ((Cx.map G).obj K) = _
  rw [hG]
  simp only [F, K, Cx.map, Pairing.tensor, Cx.mapMat_map_add]
  rfl

/-- The incoming diagram is the given exterior with a vacuum factor. Delete
that factor by the closed right unitor (F l.1272–1275). -/
def sourceNormalization (D : FramedDiagram P k B₀) :
    ((framedContext D).plug (MorseModel.emptyDiagram 0)).diagram.complex ≅ D.diagram.complex :=
  eqToIso (placed_complex D (MorseModel.emptyDiagram 0)) ≪≫
    closedTensorRightUnitor D.diagram.complex

/-- A recut of the stationary exterior leaves the cup factor and its
normal framing untouched (F l.1272–1283). -/
def recut {D E : Diagram P k Empty} (r : MovieTool.Recut D E) (cup : Diagram P k Empty) :
    MovieTool.Recut ((context D).plug cup) ((context E).plug cup) :=
  .inContext (.close emptyEmbed (.reglue (Equiv.refl _) (.left .hole cup))) r

/-- The cup and the exterior recut commute as chain maps before specialization
(F l.1272–1283). -/
theorem recut_naturality {D E : Diagram P k Empty} (r : MovieTool.Recut D E) :
    (context D).map (MorseModel.birth 0).map ≫
        (recut r (MorseModel.roundDiagram 0 (-1)).diagram).iso.hom =
      (recut r (MorseModel.emptyDiagram 0).diagram).iso.hom ≫
        (context E).map (MorseModel.birth 0).map := by
  let F := Cx.map (FoamCat.reglue (P := P) (k := k) (Equiv.refl (Empty ⊕ Empty))) ⋙
    Cx.map (FoamCat.reindex emptyEmbed)
  let cup := (MorseModel.birth (P := P) (k := k) 0).map
  change F.map (FoamCat.tensor.tensorMap (𝟙 D.complex) cup) ≫
      F.map (FoamCat.tensor.tensorMap r.iso.hom (𝟙 _)) =
    F.map (FoamCat.tensor.tensorMap r.iso.hom (𝟙 _)) ≫
      F.map (FoamCat.tensor.tensorMap (𝟙 E.complex) cup)
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (DiagramContext.disjoint_naturality r.iso.hom cup).symm

/-- The normalized map has the actual exterior as source and stores the
outgoing degree once, on the target (F l.1272–1283). -/
def normalizedMap (D : FramedDiagram P k B₀) (ext : BirthExterior (framedContext D)) :
    D.diagram.complex ⟶ (FoamCat.shiftCx (-1)).obj
      ((context D.diagram).plug (MorseModel.roundDiagram 0 0).diagram).complex :=
  (sourceNormalization D).inv ≫
    (film D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap (evaluator P k)) ≫
      (targetNormalization D.diagram).hom

/-- In reduced homology a split birth preserves homological degree and lowers
quantum degree by one (F l.1276–1280). -/
theorem normalizedMap_mem (D : FramedDiagram P k B₀) (ext : BirthExterior (framedContext D))
    {h q : ℤ} {x : D.diagram.linkComplex.H}
    (hx : x ∈ D.diagram.linkComplex.Hdeg h q) :
    FoamCat.Reduced.mapFromShift Diagram.vacuum (-1) (normalizedMap D ext) x ∈
      ((context D.diagram).plug (MorseModel.roundDiagram 0 0).diagram).linkComplex.Hdeg h
        (-1 + q) :=
  FoamCat.Reduced.mapFromShift_mem _ _ hx

set_option maxHeartbeats 800000 in
-- Compare the compositions by unfolding the dependent complexes in the split context.
/-- The outgoing normalization commutes with the exterior recut on the
circle endpoint (F l.1276–1283). -/
theorem recut_targetNormalization {D E : Diagram P k Empty} (r : MovieTool.Recut D E) :
    (recut r (MorseModel.roundDiagram 0 (-1)).diagram).iso.hom ≫ (targetNormalization E).hom =
      (targetNormalization D).hom ≫
        (FoamCat.shiftCx (-1)).map (recut r (MorseModel.roundDiagram 0 0).diagram).iso.hom := by
  let X := MovieTool.BentMorse.bareCircle (P := P) (k := k) 0
  have hid (Y : FoamCat P k Empty) : Cx.singleMap (𝟙 Y) 0 = 𝟙 (Cx.single Y 0) :=
    Cx.hom_ext (Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟩ => (Mat_.id_apply_self (Cx.single Y 0).X ()).symm)
  have h := Diagram.composeFlatOffsetIso_naturality (Equiv.refl _) emptyEmbed
    r.iso.hom (𝟙 X) (-1)
  rw [show FoamCat.shiftMap (-1) (𝟙 X) = 𝟙 (FoamCat.shiftObj X (-1)) from
    (FoamCat.shiftFunctor P k Empty (-1)).map_id X] at h
  let F := Cx.map (FoamCat.reglue (P := P) (k := k) (Equiv.refl (Empty ⊕ Empty))) ⋙
    Cx.map (FoamCat.reindex emptyEmbed)
  change F.map (FoamCat.tensor.tensorMap r.iso.hom
      (Cx.singleMap (𝟙 (FoamCat.shiftObj X (-1))) 0)) ≫ (targetNormalization E).hom =
    (targetNormalization D).hom ≫
      (FoamCat.shiftCx (-1)).map
        (F.map (FoamCat.tensor.tensorMap r.iso.hom (Cx.singleMap (𝟙 X) 0))) at h
  rw [hid, hid] at h
  exact h

end Film

end ExoticS4.Movie.SmoothSphericalCrossings.SplitBirth
