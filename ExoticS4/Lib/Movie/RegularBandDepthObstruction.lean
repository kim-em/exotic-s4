module

public import ExoticS4.Lib.Movie.PlanarIsotopyPortRecut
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
      (g.planarIsotopyMovieTrace hdisj P k A markRight right s t) :=
  fun h =>
    have hgerm : (traceOn (BandTranslation.trace vertical L p) (Icc 0 1)).SameGerm
        (traceOn (A.trace (projectionProfile L p)) (Icc 0 1)) := by
      simpa only [g.translatedMovieTrace_eq hdisj P k,
        g.planarIsotopyMovieTrace_eq hdisj P k] using h
    have hL : (range (point L p)).Nonempty :=
      ⟨_, mem_range_self (g.cutParameter hdisj false)⟩
    have he := eq_bump_of_verticalTrace_sameGerm_planar L p hL A (projectionProfile L p)
      (t := 0) (u := 1 / 2) (by norm_num) (by norm_num) hgerm
    have hzero := BandTranslation.bump_zero (t := 0) (Or.inl (by norm_num))
    have hone : BandTranslation.bump (1 / 2) = 1 :=
      BandTranslation.bump.one_of_mem_closedBall (by norm_num [BandTranslation.bump])
    zero_ne_one (hzero.symm.trans (he.trans hone))

end ExoticS4.Movie.SmoothSphericalCrossings.RegularPort
