module

public import ExoticS4.Lib.Movie.ProjectionIsotopyFraming
import Mathlib.Topology.Order.Compact

/-! # Depth variation on a collared regular band

The spatial transport of a fixed planar diagram can vary in depth. The maximum
depth of its compact carrier detects this variation in fixed pole coordinates
(F l.587–605, 692–700, 1272–1279).
-/

public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "vertical" => (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3)
local notation "verticalTrace" => BandTranslation.trace vertical

private theorem height_displacement (t : ℝ) :
    height (BandTranslation.displacement vertical t) = BandTranslation.bump t := by
  simp [BandTranslation.displacement, height, EuclideanSpace.proj, EuclideanSpace.single]

private theorem section_carrier_vertical (L : FramedLink) (p : LinkPole L) (t : ℝ) :
    (sectionAt (verticalTrace L p) t).carrier =
      (fun z => z + BandTranslation.displacement vertical t) '' range (point L p) :=
  Set.ext fun z =>
    show z - BandTranslation.displacement vertical t ∈ range (point L p) ↔ _ from
      ⟨fun hz => ⟨_, hz, sub_add_cancel _ _⟩,
        fun ⟨x, hx, hzx⟩ => hzx ▸ (add_sub_cancel_right x _).symm ▸ hx⟩

/-- A vertical translation fixes every labelled planar point throughout the
band (F l.582–601, 1272–1275). -/
theorem projectedPoint_add_vertical_displacement (L : FramedLink) (p : LinkPole L)
    (t : ℝ) (x : Parameter L) :
    plane (point L p x + BandTranslation.displacement vertical t) = projectedPoint L p x := by
  simp only [map_add, BandTranslation.displacement, map_smul,
    show plane vertical = 0 by simp [plane, EuclideanSpace.proj, EuclideanSpace.single],
    smul_zero, add_zero, projectedPoint]

private theorem exists_greatest_depth_vertical (L : FramedLink) (p : LinkPole L)
    (hL : (range (point L p)).Nonempty) :
    ∃ m : ℝ, ∀ t, IsGreatest (height '' (sectionAt (verticalTrace L p) t).carrier)
      (m + BandTranslation.bump t) :=
  let ⟨x, hx, hmax⟩ := (BandTranslation.compact_range_point L p).exists_isMaxOn hL
    height.continuous.continuousOn
  ⟨height x, fun t =>
    have hmap (z : E3) : height (z + BandTranslation.displacement vertical t) =
        height z + BandTranslation.bump t :=
      (map_add height _ _).trans (congrArg (height z + ·) (height_displacement t))
    have hc := section_carrier_vertical L p t
    ⟨⟨_, hc.symm ▸ mem_image_of_mem _ hx, hmap x⟩, fun b hb =>
      let ⟨_, hy, hey⟩ := hb
      let ⟨z, hz, hez⟩ := hc ▸ hy
      calc
        b = height (z + BandTranslation.displacement vertical t) :=
          ((congrArg height hez).trans hey).symm
        _ = height z + BandTranslation.bump t := hmap z
        _ ≤ height x + BandTranslation.bump t := add_le_add (hmax hz) le_rfl⟩⟩

private theorem section_carrier_traceOn (S : SurfaceData (SlabSpace E3)) {I : Set ℝ}
    {t : ℝ} (ht : t ∈ I) : (sectionAt (traceOn S I) t).carrier = (sectionAt S t).carrier :=
  Set.ext fun z => show ((t, z) ∈ S.carrier ∧ t ∈ I) ↔ (t, z) ∈ S.carrier from and_iff_left ht

/-- A depth-preserving planar lift can agree with the germ of a vertical
translation on a closed subband only if the translating distance is constant
there. The initial profile of the lift may be chosen independently
(F l.596–605, 692–700). -/
theorem eq_bump_of_verticalTrace_sameGerm_planar (L : FramedLink) (p : LinkPole L)
    (hL : (range (point L p)).Nonempty) (A : CollaredPlanarIsotopy) (S : SurfaceData E3)
    {l r t u : ℝ} (ht : t ∈ Icc l r) (hu : u ∈ Icc l r)
    (h : (traceOn (verticalTrace L p) (Icc l r)).SameGerm (traceOn (A.trace S) (Icc l r))) :
    BandTranslation.bump t = BandTranslation.bump u :=
  let ⟨m, hmax⟩ := exists_greatest_depth_vertical L p hL
  have depth_eq {a : ℝ} (ha : a ∈ Icc l r) :
      height '' (sectionAt (verticalTrace L p) a).carrier = height '' S.carrier :=
    have he : (sectionAt (traceOn (verticalTrace L p) (Icc l r)) a).carrier =
        (sectionAt (traceOn (A.trace S) (Icc l r)) a).carrier :=
      congrArg ((fun z : E3 => (a, z)) ⁻¹' ·) h.1
    have hc := (section_carrier_traceOn (verticalTrace L p) ha).symm.trans
      (he.trans (section_carrier_traceOn (A.trace S) ha))
    (congrArg (height '' ·) hc).trans (A.depthImage_section S a)
  have ht' : IsGreatest (height '' S.carrier) (m + BandTranslation.bump t) :=
    depth_eq ht ▸ hmax t
  have hu' : IsGreatest (height '' S.carrier) (m + BandTranslation.bump u) :=
    depth_eq hu ▸ hmax u
  add_left_cancel (ht'.unique hu')

open scoped ContDiff Manifold

namespace CollaredProjectionIsotopy

/-- The ambient spatial motion from the depth obstruction covers the identity
on the plane and preserves the ordered normal equation under pullback
(F l.596–605, 692–700). -/
def verticalTranslation : CollaredProjectionIsotopy where
  planar :=
    { atHeight := fun _ => Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞
      smooth := contMDiff_snd
      fixed := fun _ _ _ => rfl
      orientation := fun _ _ => by
        change 0 < crossingDet (fderiv ℝ id _ (1, 0)) (fderiv ℝ id _ (0, 1))
        simp [crossingDet] }
  spatial t :=
    { toEquiv := Equiv.addRight (BandTranslation.displacement vertical t)
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
  spatial_smooth := contMDiff_snd.add
    ((BandTranslation.bump.contDiff.contMDiff.comp contMDiff_fst).smul contMDiff_const)
  plane_spatial t z := by
    change plane (z + BandTranslation.displacement vertical t) = plane z
    simp [BandTranslation.displacement, plane, EuclideanSpace.proj, EuclideanSpace.single]
  spatial_fixed t ht z := by
    change z + BandTranslation.displacement vertical t = z
    simp [BandTranslation.displacement, BandTranslation.bump_zero ht]
  normal _ := ContinuousLinearEquiv.refl ℝ E2
  normal_smooth := contDiff_snd
  normal_fixed _ _ _ := rfl

/-- The model recovers the exact trace used in the depth obstruction,
including the full defining function, on every subband (F l.596–605, 692–700). -/
theorem verticalTranslation_trace (L : FramedLink) (p : LinkPole L) :
    verticalTranslation.trace ⟨range (point L p), normalEquation L p⟩ = verticalTrace L p := by
  unfold CollaredProjectionIsotopy.trace BandTranslation.trace
  rfl

/-- The same model fixes every projected label and increases the maximum
depth by one at the middle level whenever the carrier is nonempty
(F l.596–605, 1272–1279). -/
theorem verticalTranslation_midpoint (L : FramedLink) (p : LinkPole L)
    (hL : (range (point L p)).Nonempty) :
    (∀ t x, plane (verticalTranslation.spatial t (point L p x)) = projectedPoint L p x) ∧
    ∃ m : ℝ,
      IsGreatest (height '' (sectionAt (verticalTranslation.trace
        ⟨range (point L p), normalEquation L p⟩) 0).carrier) m ∧
      IsGreatest (height '' (sectionAt (verticalTranslation.trace
        ⟨range (point L p), normalEquation L p⟩) (1 / 2)).carrier) (m + 1) := by
  rw [verticalTranslation_trace]
  obtain ⟨m, hm⟩ := exists_greatest_depth_vertical L p hL
  have hone : BandTranslation.bump (1 / 2) = 1 :=
    BandTranslation.bump.one_of_mem_closedBall (by norm_num [BandTranslation.bump])
  exact ⟨projectedPoint_add_vertical_displacement L p, m,
    by simpa only [BandTranslation.bump_zero (Or.inl (by norm_num : (0 : ℝ) ≤ 1 / 4)),
      add_zero] using hm 0,
    by simpa only [hone] using hm (1 / 2)⟩

private def rotation (t : ℝ) : ℂ :=
  Complex.exp ((↑(BandTranslation.bump t * Real.pi) : ℂ) * Complex.I)

/-- The vertical translation together with a rotation of the two ordered
normal coordinates through angle π at the middle level
(F l.596–605, 1276–1279). -/
def verticalRotation : CollaredProjectionIsotopy :=
  { verticalTranslation with
    normal := fun t =>
      let ha := Complex.exp_ne_zero ((↑(BandTranslation.bump t * Real.pi) : ℂ) * Complex.I)
      (LinearEquiv.ofBijective (normalMul (rotation t)).toLinearMap
        ⟨injective_normalMul ha, surjective_normalMul ha⟩).toContinuousLinearEquiv
    normal_smooth := by
      have h : ContDiff ℝ ∞ rotation := by
        unfold rotation
        exact ((Complex.ofRealCLM.contDiff.comp (BandTranslation.bump.contDiff.mul
          contDiff_const)).mul contDiff_const).cexp
      exact normalComplex.symm.contDiff.comp
        ((h.comp contDiff_fst).mul (normalComplex.contDiff.comp contDiff_snd))
    normal_fixed := fun t ht n => by
      apply normalComplex.injective
      change normalComplex (normalMul (rotation t) n) = normalComplex n
      simp [rotation, BandTranslation.bump_zero ht] }

/-- The actual nonzero vertical normal coordinate is reversed at the
middle level of the rotated band. The degree theorem for the moving phase
therefore applies even when the ordered frame changes
(F l.596–605, 1276–1283). -/
theorem verticalRotation_midpoint (L : FramedLink) (p : LinkPole L)
    (i : Fin (SphericalLinkCircles.count L)) (z : Circle) :
    verticalRotation.movingVerticalCoordinate L p i (1 / 2) z =
      -verticalCoordinate L p i z := by
  have hone : BandTranslation.bump (1 / 2) = 1 :=
    BandTranslation.bump.one_of_mem_closedBall (by norm_num [BandTranslation.bump])
  have hrot : rotation (1 / 2) = -1 := by
    rw [rotation, hone, one_mul, Complex.exp_pi_mul_I]
  have hn (x : E2) : verticalRotation.normal (1 / 2) x = -x := by
    apply normalComplex.injective
    change normalComplex (normalMul (rotation (1 / 2)) x) = _
    rw [normalComplex_normalMul, hrot, neg_one_mul, map_neg]
  have he :
      (sectionAt (verticalRotation.trace (RegularPort.projectionProfile L p)) (1 / 2)).f =
        -(sectionAt (verticalTranslation.trace (RegularPort.projectionProfile L p)) (1 / 2)).f := by
    funext x
    change verticalRotation.normal (1 / 2) _ = _
    exact hn _
  unfold movingVerticalCoordinate
  rw [he]
  change normalComplex (fderiv ℝ
    (-(sectionAt (verticalTranslation.trace ⟨range (point L p), normalEquation L p⟩) (1 / 2)).f)
    (point L p ⟨i, z⟩ + BandTranslation.displacement vertical (1 / 2)) vertical) = _
  rw [verticalTranslation_trace, fderiv_neg, neg_apply, map_neg,
    BandTranslation.normal_fderiv, verticalCoordinate]

end CollaredProjectionIsotopy

end ExoticS4.Movie.SmoothSphericalCrossings

namespace ExoticS4.Movie.SmoothSphericalCrossings.RegularPort

open Set

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "vertical" => (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3)

variable {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
  {hK : ∀ v, IsVertexSquare L p v (K v)} (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
  {i : Fin (Nat.card (projectionVertices L p))} (g : RegularPort hK i)
  {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)

/-- At a regular port the vertically translated word and a depth-preserving
planar-isotopy word have different spatial carriers. This holds for all choices
of cuts and subdivisions, even with common decorated ends
(F l.596–605, 692–700, 1272–1279). -/
theorem translatedMovieTrace_no_sameGerm_planarIsotopy (A : CollaredPlanarIsotopy)
    (left right : FramedMovie.ProductCuts 0 1) (markLeft markRight : ℝ → Bool × Bool)
    (s t : Bool × Bool) :
    ¬ (g.translatedMovieTrace hdisj P k vertical markLeft left s t).SameGerm
      (g.planarIsotopyMovieTrace hdisj P k (.ofPlanar A) markRight right s t) :=
  fun h =>
    have hgerm : (traceOn (BandTranslation.trace vertical L p) (Icc 0 1)).SameGerm
        (traceOn (A.trace (projectionProfile L p)) (Icc 0 1)) := by
      simpa only [g.translatedMovieTrace_eq hdisj P k,
        g.planarIsotopyMovieTrace_eq hdisj P k, CollaredProjectionIsotopy.ofPlanar_trace] using h
    have hL : (range (point L p)).Nonempty :=
      ⟨_, mem_range_self (g.cutParameter hdisj false)⟩
    have he := eq_bump_of_verticalTrace_sameGerm_planar L p hL A (projectionProfile L p)
      (t := 0) (u := 1 / 2) (by norm_num) (by norm_num) hgerm
    have hzero := BandTranslation.bump_zero (t := 0) (Or.inl (by norm_num))
    have hone : BandTranslation.bump (1 / 2) = 1 :=
      BandTranslation.bump.one_of_mem_closedBall (by norm_num [BandTranslation.bump])
    zero_ne_one (hzero.symm.trans (he.trans hone))

open CategoryTheory Gl2.Tangle

/-- The two readings of the depth obstruction by finite recuts give the same
signed chain map. The moving normal framing computes the decorated diagram
used by each word at every chosen cut (F l.596–605, 692–700, 1272–1283). -/
theorem verticalTranslation_recut [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (left right : FramedMovie.ProductCuts 0 1) (markLeft markRight : ℝ → Bool × Bool)
    (s t : Bool × Bool) :
    let A := CollaredProjectionIsotopy.verticalTranslation
    let T := g.planarIsotopyTemplates hdisj P k
    let D := g.framed hdisj P k s.1 s.2
    let E := g.framed hdisj P k t.1 t.2
    let move := g.planarIsotopyLocalMove hdisj P k A A left right markLeft markRight s t
      (FramedMovie.identity (T := T) D) (FramedMovie.identity (T := T) E)
    let evaluate := @LocalTemplates.SignedEvaluator.eventMap _ _ _ _ _ _ _ _ _
      (g.planarIsotopyEvaluator hdisj P k)
    (∀ a m, g.movingFramed hdisj P k A a m = g.framed hdisj P k m.1 m.2) ∧
      Cx.Homotopic (move.left.map evaluate) (move.right.map evaluate) :=
  ⟨g.movingFramed_eq hdisj P k _,
    g.planarIsotopyLocalMove_homotopic hdisj P k _ _ left right markLeft markRight s t _ _⟩

end ExoticS4.Movie.SmoothSphericalCrossings.RegularPort
